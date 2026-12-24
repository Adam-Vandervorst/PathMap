//! Functionality for working with the `.paths` data format
//!
//! `.paths` is a compressed trie-based representation suitable for writing to a file.
//!
//! `.paths` data does not contain values, so the `_auxdata` functions allow values to
//! be associated with path indices.

use libz_ng_sys::*;
use crate::PathMap;
use crate::TrieValue;
use crate::alloc::Allocator;
use crate::zipper::{
  ZipperReadOnlyConditionalIteration,
  ZipperWriting,
  ZipperIteration,
  ZipperPath,
  ZipperValues,
};

#[cfg(feature="nightly")]
#[path="paths_serialization_nightly.rs"]
mod paths_serialization_nightly;
#[cfg(feature="nightly")]
pub use paths_serialization_nightly::*;

#[path="paths_serialization_sort.rs"]
mod paths_serialization_sort;
pub use paths_serialization_sort::sort_paths;

#[path="paths_serialization_sort_par.rs"]
mod paths_serialization_sort_par;
pub use paths_serialization_sort_par::{sort_paths as sort_paths_par};

/// Statistics from a `serialize` operation
#[derive(Debug, Clone, Copy)]
pub struct SerializationStats {
  /// The number of output bytes written to the target
  pub bytes_out  : usize,
  /// The number of serialized (uncompressed) bytes
  pub bytes_in   : usize,
  /// The total number of paths that were serialized
  pub path_count : usize
}

/// Statistics from a `deserialize` operation
#[derive(Debug, Clone, Copy)]
pub struct DeserializationStats {
  /// The number of input bytes read from the source
  pub bytes_in   : usize,
  /// The number of deserialized (uncompressed) path bytes
  pub bytes_out  : usize,
  /// The total number of path insert attempts (i.e. paths in the source)
  pub path_count : usize
}

// zlib accepts null allocator callbacks, but the Rust bindings declare them as
// non-null function pointers. Keep the zeroed storage uninitialized until C
// replaces those callbacks, without ever constructing an invalid Rust value.
fn zeroed_z_stream() -> std::mem::MaybeUninit<z_stream> {
  std::mem::MaybeUninit::zeroed()
}

/// Serializes each value's path from the focus of `rz` into `.paths` data written to `target`
///
/// A value at the focus itself is included, as the zero-length path.
pub fn serialize_paths<'a, V, W, RZ>(rz: RZ, target: &mut W) -> std::io::Result<SerializationStats>
  where
    V: TrieValue,
    RZ: ZipperReadOnlyConditionalIteration<'a, V> + ZipperPath,
    W: std::io::Write
{
  serialize_paths_with_auxdata(rz, target, |_, _, _| {})
}

/// Serializes each value's path from the focus of `rz` into `.paths` data written to `target`
///
/// A value at the focus itself is included, as the zero-length path.
///
/// The `fv` closure is called for each path, permitting values to be serialized separately
/// and associated with path indices
pub fn serialize_paths_with_auxdata<'a, V : TrieValue, RZ : ZipperValues<V> + ZipperIteration + ZipperPath, W: std::io::Write, F: FnMut(usize, &[u8], &V) -> ()>(mut rz: RZ, target: &mut W, mut fv: F) -> std::io::Result<SerializationStats> {
  let mut k = 0;
  //GOAT, old implementation.  Delete.
  // serialize_paths_from_func(target, &mut rz, |rz| {
  //    match rz.to_next_get_val_with_witness(&witness) {
  //      None => { Ok(None) }
  //      Some(v) => {
  //        let path = rz.path();
  //        fv(k, path, v);
  //        k += 1;

  //        //SAFETY: `for_each_path_serialize` finishes with the path returned from this closure
  //        // before it invokes the closure again.  The `rz` path() will remain valid until the `rz`
  //        // is modified again, and we have ownership of the rz and only modify it within this closure
  //        //
  //        Ok(Some(unsafe { std::mem::transmute(path) }))
  //      }
  //    }
  // })
  //`to_next_val` moves off the focus before it looks for a value, so the value at the focus, which
  // is the zero-length path, has to be picked up before the first step
  let mut is_first = true;
  serialize_paths_from_funcs(target, &mut rz, |rz| {
    if core::mem::take(&mut is_first) && rz.is_val() {
      return Ok(true)
    }
    Ok(rz.to_next_val())
  }, |rz| {
    let path = rz.path();
    fv(k, path, rz.val().unwrap());
    k += 1;
    Some(path)
  })
}

/// Generates `.paths` data by invoking arbitrary closures
///
/// Warning: the size of the individual path serialization can be double exponential in the size of the PathMap
///
///NOTE: This function takes two closures because of a limitation in the borrow checker.
/// borrowck isn't smart enough to allow one closure to take a mutable borrow of the `PathSrc`
/// object, and return a const reborrow, and then allow the original mutable reference to
/// be used again after the reborrow was dropped.  Doing the reborrow in the loop works around
/// this limitation.
///
///When the borrow checker becomes more capable, we can try to collapse this function to take
/// one closure instead of two.
pub fn serialize_paths_from_funcs<PathSrc, AdvanceF, PathF, W>(target: &mut W, src: &mut PathSrc, mut advance_f: AdvanceF, mut path_f: PathF) -> std::io::Result<SerializationStats>
where
  AdvanceF: FnMut(&mut PathSrc) -> std::io::Result<bool>,
  PathF: FnMut(&PathSrc) -> Option<&[u8]>,
  W: std::io::Write,
{
  const CHUNK: usize = 4096; // not tuned yet
  let mut buffer = [0u8; CHUNK];

  let mut storage = zeroed_z_stream();
  let mut ret = unsafe { zng_deflateInit(storage.as_mut_ptr(), 7) };
  assert_eq!(ret, Z_OK);
  // SAFETY: successful initialization installs valid callbacks. Borrow in place
  // because zlib retains the stream's address for the duration of its use.
  let strm = unsafe { storage.assume_init_mut() };

  let mut total_paths : usize = 0;
  while advance_f(src)? {
    let p = match path_f(src) {
      Some(p) => p,
      None => continue,
    };

    // println!("healthy {:?}", unsafe { slice_from_raw_parts(&strm as *const z_stream as *const u8, 104).as_ref() });
    let l = p.len();
    // println!("({l}) {:?}", p);
    let mut lin = (l as u32).to_le_bytes();
    strm.avail_in = 4;
    strm.next_in = lin.as_mut_ptr();

    // todo (Adam): this is stupid/simple code; the following two blocks should be merged and write out the path length and path together
    loop {
      strm.avail_out = CHUNK as _;
      strm.next_out = buffer.as_mut_ptr();
      ret = unsafe { deflate(strm, Z_NO_FLUSH) };
      assert_ne!(ret, Z_STREAM_ERROR);
      let have = CHUNK - strm.avail_out as usize;
      target.write_all(&mut buffer[..have])?;
      if strm.avail_out != 0 { break }
    }
    assert_eq!(strm.avail_in, 0);

    strm.avail_in = l as _;
    strm.next_in = p.as_ptr().cast_mut();
    loop {
      strm.avail_out = CHUNK as _;
      strm.next_out = buffer.as_mut_ptr();
      ret = unsafe { deflate(strm, Z_NO_FLUSH) };
      assert_ne!(ret, Z_STREAM_ERROR);
      let have = CHUNK - strm.avail_out as usize;
      target.write_all(&mut buffer[..have])?;
      if strm.avail_out != 0 { break }
    }
    assert_eq!(strm.avail_in, 0);


    total_paths += 1;
  }
  loop {
    strm.avail_out = CHUNK as _;
    strm.next_out = buffer.as_mut_ptr();
    ret = unsafe { deflate(strm, Z_FINISH) };
    let have = CHUNK - strm.avail_out as usize;
    target.write_all(&buffer[..have])?;
    if ret == Z_STREAM_END { break; }
    assert_eq!(ret, Z_OK);
  }
  ret = unsafe { deflateEnd(strm) };
  assert_eq!(ret, Z_OK);

  Ok(SerializationStats {
    bytes_out  : strm.total_out, 
    bytes_in   : strm.total_in,
    path_count : total_paths
  })
}

/// Deserializes each path from the `.paths` data in `source`, and grafts the resulting data at
/// the focus of `wz`
pub fn deserialize_paths<V: TrieValue, A: Allocator, WZ : ZipperWriting<V, A>, R: std::io::Read>(wz: WZ, source: R, v: V) -> std::io::Result<DeserializationStats> {
  deserialize_paths_with_auxdata(wz, source, |_, _| v.clone())
}

/// Deserializes each path from the `.paths` data in `source`, and grafts the resulting data at
/// the focus of `wz`
///
/// Values are constructed with the supplied `fv` closure.
/// See [serialize_paths_with_auxdata]
pub fn deserialize_paths_with_auxdata<V: TrieValue, A: Allocator, WZ : ZipperWriting<V, A>, R: std::io::Read, F: Fn(usize, &[u8]) -> V>(mut wz: WZ, source: R, fv: F) -> std::io::Result<DeserializationStats> {
  let mut submap = PathMap::new_in(wz.alloc());
  let r = for_each_deserialized_path(source, |k, p| {
    let v = fv(k, p);
    submap.set_val_at(p, v);
    Ok(())
  });
  wz.graft_map(submap);
  r
}

/// Deserializes each path from the `.paths` data in `source`, calling `f` for each path
pub fn for_each_deserialized_path<R: std::io::Read, F: FnMut(usize, &[u8]) -> std::io::Result<()>>(mut source: R, mut f: F) -> std::io::Result<DeserializationStats> {
  use libz_ng_sys::*;
  const IN: usize = 1024;
  const OUT: usize = 2048;
  let mut ibuffer = [0u8; IN];
  let mut obuffer = [0u8; OUT];
  let mut l = 0u32;
  let mut lbuf = [0u8; 4];
  let mut lbuf_offset = 0;
  let mut finished_path = true;
  let mut total_paths : usize = 0usize;
  let mut storage = zeroed_z_stream();
  let mut ret = unsafe { zng_inflateInit(storage.as_mut_ptr()) };
  if ret != Z_OK { return Err(std::io::Error::new(std::io::ErrorKind::Other, "failed to init zlib-ng inflate")) }
  // SAFETY: successful initialization installs valid callbacks; keep the
  // initialized stream in its original storage while zlib uses it.
  let strm = unsafe { storage.assume_init_mut() };
  let mut wz_buf = vec![];
  // if statement in loop that emulates goto for the many to many ibuffer-obuffer relation
  'reading: loop {
    strm.avail_in = source.read(&mut ibuffer)? as _;
    if strm.avail_in == 0 { break; }
    strm.next_in = &mut ibuffer as _;

    'decompressing: loop {
      strm.avail_out = OUT as _;
      strm.next_out = obuffer.as_mut_ptr();
      let mut pos = 0usize;

      ret = unsafe { inflate(strm, Z_NO_FLUSH) };
      if ret == Z_STREAM_ERROR { return Err(std::io::Error::new(std::io::ErrorKind::Other, "Z_STREAM_ERROR")) }
      if strm.avail_out as usize == OUT {
        if ret == Z_STREAM_END { break 'reading }
        else { continue 'reading }
      }
      let end = OUT - strm.avail_out as usize;

      'descending: loop {
        if finished_path {
          let have = (end - pos).min(4-lbuf_offset);
          lbuf[lbuf_offset..lbuf_offset+have].copy_from_slice(&obuffer[pos..pos+have]);
          pos += have;
          lbuf_offset += have;
          if lbuf_offset == 4 {
            l = u32::from_le_bytes(lbuf);
            lbuf_offset = 0;
          } else {
            if strm.avail_in == 0 { continue 'reading }
            else { continue 'decompressing }
          }
        }

        if pos + l as usize <= end {
          wz_buf.extend(&obuffer[pos..pos + l as usize]);
          f(total_paths, &wz_buf[..])?;
          wz_buf.clear();
          total_paths += 1;
          pos += l as usize;
          finished_path = true;
          if pos == end { continue 'decompressing }
          else { continue 'descending }
        } else {
          wz_buf.extend(&obuffer[pos..end]);
          finished_path = false;
          l -= (end-pos) as u32;
          if strm.avail_in == 0 { continue 'reading }
          else { continue 'decompressing }
        }
      }
    }
  }

  unsafe { inflateEnd(strm) };

  Ok(DeserializationStats {
    bytes_in   : strm.total_in,
    bytes_out  : strm.total_out, 
    path_count : total_paths
  })
}

#[cfg(test)]
mod test {
  use crate::zipper::{ZipperIteration, ZipperValues, ZipperValuesAt};
  use super::*;

  #[cfg(not(miri))] // miri really hates the zlib-ng-sys C API
  #[test]
  fn path_serialize_deserialize() {
    let mut btm = PathMap::new();
    let rs = ["arrow", "bow", "cannon", "roman", "romane", "romanus", "romulus", "rubens", "ruber", "rubicon", "rubicundus", "rom'i"];
    rs.iter().for_each(|r| { btm.set_val_at(r.as_bytes(), ()); });
    let mut v = vec![];
    match serialize_paths(btm.read_zipper(), &mut v) {
      Ok(SerializationStats { bytes_out : c, bytes_in : bw, path_count : pw}) => {
        println!("ser {} {} {}", c, bw, pw);
        println!("vlen {}", v.len());

        let mut restored_btm = PathMap::new();
        match deserialize_paths(restored_btm.write_zipper(), v.as_slice(), ()) {
          Ok(DeserializationStats { bytes_in : c, bytes_out : bw, path_count : pw}) => {
            println!("de {} {} {}", c, bw, pw);

            let mut lrz = restored_btm.read_zipper();
            while lrz.to_next_val() {
              assert!(btm.contains(lrz.path()), "{}", std::str::from_utf8(lrz.path()).unwrap());
            }

            let mut rrz = btm.read_zipper();
            while rrz.to_next_val() {
              assert!(restored_btm.contains(rrz.path()));
            }
          }
          Err(e) => { println!("de e {}", e) }
        }
      }
      Err(e) => { println!("ser e {}", e) }
    }
  }

  #[cfg(not(miri))] // miri really hates the zlib-ng-sys C API
  #[test]
  fn path_serialize_deserialize_blow_out_buffer() {
    for zeros in 0..10 {
      println!("{zeros} zeros");
      let mut btm = PathMap::new();
      let mut rs = vec![];
      for i in 0..400 {
        rs.push(format!("{}{}{}{}", "0".repeat(zeros), i/100, (i/10)%10, i%10))
      }
      rs.iter().for_each(|r| { btm.set_val_at(r.as_bytes(), ()); });

      let mut v = vec![];
      match serialize_paths(btm.read_zipper(), &mut v) {
        Ok(SerializationStats { bytes_out : c, bytes_in : bw, path_count : pw}) => {
          println!("ser {} {} {}", c, bw, pw);
          println!("vlen {}", v.len());

          let mut restored_btm = PathMap::new();
          match deserialize_paths(restored_btm.write_zipper(), v.as_slice(), ()) {
          Ok(DeserializationStats { bytes_in : c, bytes_out : bw, path_count : pw}) => {
              println!("de {} {} {}", c, bw, pw);

              let mut lrz = restored_btm.read_zipper();
              while lrz.to_next_val() {
                assert!(btm.contains(lrz.path()), "{}", std::str::from_utf8(lrz.path()).unwrap());
              }

              let mut rrz = btm.read_zipper();
              while rrz.to_next_val() {
                assert!(restored_btm.contains(rrz.path()));
              }
            }
            Err(e) => { println!("de e {}", e) }
          }
        }
        Err(e) => { println!("ser e {}", e) }
      }
    }
  }

  #[cfg(not(miri))] // miri really hates the zlib-ng-sys C API
  #[test]
  fn path_serialize_deserialize_values() {
    let mut btm = PathMap::new();
    let rs = ["arrow", "bow", "cannon", "roman", "romane", "romanus", "romulus", "rubens", "ruber", "rubicon", "rubicundus", "rom'i"];
    rs.iter().enumerate().for_each(|(i, r)| { btm.set_val_at(r.as_bytes(), i); });
    let mut values = vec![];
    let mut v = vec![];
    match serialize_paths_with_auxdata(btm.read_zipper(), &mut v,
                          |c, _p, value| { assert_eq!(values.len(), c); values.push(*value) }) {
      Ok(SerializationStats { bytes_out : c, bytes_in : bw, path_count : pw}) => {
        println!("ser {} {} {}", c, bw, pw);
        println!("vlen {}", v.len());

        let mut restored_btm = PathMap::new();
        match deserialize_paths_with_auxdata(restored_btm.write_zipper(), v.as_slice(), |c, _p| values[c]) {
          Ok(DeserializationStats { bytes_in : c, bytes_out : bw, path_count : pw}) => {
            println!("de {} {} {}", c, bw, pw);

            let mut lrz = restored_btm.read_zipper();
            while lrz.to_next_val() {
              assert_eq!(btm.val_at(lrz.path()), Some(lrz.val().unwrap()));
            }

            let mut rrz = btm.read_zipper();
            while rrz.to_next_val() {
              assert_eq!(restored_btm.val_at(rrz.path()), Some(rrz.val().unwrap()));
            }
          }
          Err(e) => { println!("de e {}", e) }
        }
      }
      Err(e) => { println!("ser e {}", e) }
    }
  }

  #[cfg(not(miri))] // miri really hates the zlib-ng-sys C API
  #[test]
  fn path_serialize_deserialize_long_paths_cross_chunk_boundary() {
    // Paths chosen around the internal 4096-byte compression CHUNK. The dense
    // representation cannot safely build a single path much longer than 2048
    // bytes on the test thread, so its fixture uses two such paths to cross the
    // chunk while still exercising the decompressor's 2048-byte output buffer.
    // Deterministic xorshift contents make failures reproduce.
    let mut state = 0x9e3779b97f4a7c15_u64;
    let mut next = move || { state ^= state << 13; state ^= state >> 7; state ^= state << 17; state };
    #[cfg(feature = "all_dense_nodes")]
    let lengths = [7usize, 2049, 2049];
    #[cfg(not(feature = "all_dense_nodes"))]
    let lengths = [7usize, 2049, 4097, 24000];
    let mut btm = PathMap::new();
    let mut paths = vec![];
    for &len in &lengths {
      let path: Vec<u8> = (0..len).map(|_| (next() >> 33) as u8).collect();
      btm.set_val_at(&path[..], ());
      paths.push(path);
    }

    let mut v = vec![];
    let ser = serialize_paths(btm.read_zipper(), &mut v).unwrap();
    assert_eq!(ser.path_count, lengths.len());
    assert!(ser.bytes_in > 4096, "the input must span the compression chunk size");

    let mut restored = PathMap::new();
    let de = deserialize_paths(restored.write_zipper(), v.as_slice(), ()).unwrap();
    assert_eq!(de.path_count, lengths.len());

    for path in &paths {
      assert!(restored.contains(&path[..]), "path of len {} lost in round-trip", path.len());
    }
    let mut rz = restored.read_zipper();
    let mut restored_count = 0;
    while rz.to_next_val() { restored_count += 1; }
    assert_eq!(restored_count, lengths.len(), "no extra paths may appear");
  }

  #[cfg(all(not(miri), not(feature = "all_dense_nodes")))]
  #[test]
  fn path_serialize_deserialize_very_long_paths_cross_multiple_chunks() {
    // Keep coverage for paths that individually span multiple decompressor
    // output buffers. Dense byte nodes cannot construct these paths without
    // overflowing the test thread's stack.
    let mut state = 0x9e3779b97f4a7c15_u64;
    let mut next = move || { state ^= state << 13; state ^= state >> 7; state ^= state << 17; state };
    let lengths = [7usize, 2049, 4097, 24000];
    let mut btm = PathMap::new();
    let mut paths = vec![];
    for &len in &lengths {
      let path: Vec<u8> = (0..len).map(|_| (next() >> 33) as u8).collect();
      btm.set_val_at(&path[..], ());
      paths.push(path);
    }

    let mut v = vec![];
    let ser = serialize_paths(btm.read_zipper(), &mut v).unwrap();
    assert_eq!(ser.path_count, lengths.len());
    assert!(ser.bytes_in > 4096, "the input must span the compression chunk size");

    let mut restored = PathMap::new();
    let de = deserialize_paths(restored.write_zipper(), v.as_slice(), ()).unwrap();
    assert_eq!(de.path_count, lengths.len());

    for path in &paths {
      assert!(restored.contains(&path[..]), "path of len {} lost in round-trip", path.len());
    }
    let mut rz = restored.read_zipper();
    let mut restored_count = 0;
    while rz.to_next_val() { restored_count += 1; }
    assert_eq!(restored_count, lengths.len(), "no extra paths may appear");
  }

  /// A value at the focus of the zipper is serialized too, as the zero-length path, so a map's
  /// root value survives a round trip
  #[cfg(not(miri))] // miri really hates the zlib-ng-sys C API
  #[test]
  fn path_serialize_deserialize_focus_value() {
    use crate::zipper::ZipperMoving;

    let mut btm = PathMap::<usize>::new();
    btm.set_val_at([], 5);
    btm.set_val_at([1u8], 6);
    btm.set_val_at([1u8, 2], 7);

    let mut paths = vec![];
    let mut values = vec![];
    let mut v = vec![];
    let stats = serialize_paths_with_auxdata(btm.read_zipper(), &mut v, |c, p, value| {
      assert_eq!(values.len(), c);
      paths.push(p.to_vec());
      values.push(*value);
    }).unwrap();
    assert_eq!(stats.path_count, 3);
    assert_eq!(paths, vec![vec![], vec![1], vec![1, 2]]);
    assert_eq!(values, vec![5, 6, 7]);

    let mut restored_btm = PathMap::<usize>::new();
    let stats = deserialize_paths_with_auxdata(restored_btm.write_zipper(), v.as_slice(), |c, _p| values[c]).unwrap();
    assert_eq!(stats.path_count, 3);
    assert_eq!(restored_btm.iter().collect::<Vec<_>>(), btm.iter().collect::<Vec<_>>());

    //The same from a focus below the root.  The value there is the first one written
    let mut rz = btm.read_zipper();
    rz.descend_to([1u8]);
    let mut paths = vec![];
    let mut v = vec![];
    let stats = serialize_paths_with_auxdata(rz, &mut v, |_c, p, _value| paths.push(p.to_vec())).unwrap();
    assert_eq!(stats.path_count, 2);
    assert_eq!(paths, vec![vec![1], vec![1, 2]]);

    //Nothing extra is written when the focus has no value
    let mut v = vec![];
    let stats = serialize_paths(btm.read_zipper_at_path([9u8]), &mut v).unwrap();
    assert_eq!(stats.path_count, 0);
    let mut no_root_val = btm.clone();
    no_root_val.remove_val_at([], false);
    let mut v = vec![];
    let stats = serialize_paths(no_root_val.read_zipper(), &mut v).unwrap();
    assert_eq!(stats.path_count, 2);
  }
}

// corpus.md §5.Z.1 A-bytes-index-guarded ✅ R-PanicSite

// `byte_get` and `byte_put` never panic. An index past the end gives `None` or `false`, and an in-range write lands.
//~ OUTCOME value 1
fn main() -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    let far = byte_put(array_view_mut(&mut b), 9, 7u8);
    let ok = byte_put(array_view_mut(&mut b), 3, 7u8);
    let v = match byte_get(array_view(&b), 3) { Some(x) => x, None => 0u8 };
    if far { 0 } else { if ok { if v == 7u8 { 1 } else { 0 } } else { 0 } }
}

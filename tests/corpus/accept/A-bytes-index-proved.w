// corpus.md §5.Z.2 A-bytes-index-proved ✅ R-EntryFact

// `byte_at` without `[p]` is the proved form: a `Array[4] u8`'s length is the constant 4, and a view's `b.len` a fact term like `Buf.len`, so `0 < 4` and the guarded `i < b.len` discharge both reads with no `Panic`.
//~ OUTCOME value 1
fn at(b: &Slice u8, i: usize) -> u8 {
    if i < bytes_len(b) { byte_at(b, i) } else { 0u8 }
}
fn main() -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    let v = byte_at(array_view(&b), 0);
    let w = at(array_view(&b), 9usize);
    if v == 0u8 { if w == 0u8 { 1 } else { 0 } } else { 0 }
}

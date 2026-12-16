// corpus.md §5.S.2 A-frozen-bytes-stored-before-borrow ✅ value 14: a word stored through `&mut b`, then read through a reborrow of it and through `&b`, both taken after the store
// The store stamps `b` (`stamp_bytes`, decision 6700), before `r = &*m` and `w = &b` take their stamps, so neither walk meets a write after its borrow: a byte store is seen only by a borrow it follows.
//~ OUTCOME value 14
fn main() -> u32 {
    let b = array_repeat(0u8, 4);
    let m = &mut b;
    store_le<u32>(array_view_mut(m), 0usize, 7u32);
    let r = &*m;
    let x = load_le<u32>(array_view(r), 0usize);
    let w = &b;
    x +% load_le<u32>(array_view(w), 0usize)
}

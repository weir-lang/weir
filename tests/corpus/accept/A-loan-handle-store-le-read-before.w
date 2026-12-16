// corpus.md §5.S.2 A-loan-handle-store-le-read-before ✅ value 7: R-loan-handle-store-le's neighbour, a shared reborrow of the bytes through `m`, read before `store_le` writes through `m`
// `w = &*m` borrows `b` through `m`, so it ends no loan (R-Loan clause 14); its loan is dead when `store_le(m, …)` ends it (decision 6581). An independent `&b` there would end `m`'s loan itself (decision 7182).
//~ OUTCOME value 7
fn main() -> u32 {
    let b = array_repeat(0u8, 4);
    let m = &mut b;
    let w = &*m;
    let x = load_le<u32>(array_view(w), 0usize);
    store_le<u32>(array_view_mut(m), 0usize, 7u32);
    x +% load_le<u32>(array_view(&b), 0usize)
}

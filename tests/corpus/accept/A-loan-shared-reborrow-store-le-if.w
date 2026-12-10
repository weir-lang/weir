// corpus.md §5.S.4 A-loan-shared-reborrow-store-le-if ✅ value 0: R-loan-shared-ends-mut-store-le-if's neighbour, the shared borrow a reborrow through the `&mut`, read before the write (decision 7200)
// Differs from R-loan-shared-ends-mut-store-le-if in one thing; R-Loan clause 14 holds both ways, and here no shared and mutable borrow of one place are both used.
//~ OUTCOME value 0
fn main[p: Panic]() -> u32 {
    let b = bytes_new(4);
    let m = &mut b;
    let w = &*m;
    let t = load_le<u32>(w, 0usize);
    let c = true;
    store_le<u32>[p](if c { m } else { m }, 0usize, 7u32);
    t
}

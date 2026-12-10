// corpus.md §5.S.4 A-loan-reborrow-read-before-store-le-if ✅ value 0: R-loan-use-ends-reborrow-store-le-if's neighbour, the reborrow `w = &*m` read before `m` is used again (decision 7200)
// Differs from R-loan-use-ends-reborrow-store-le-if in one thing: `t = *w` before the use of `m`, so the reborrow is dead when that use ends it, as Rust's NLL has it.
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

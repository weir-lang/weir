// corpus.md §5.K.55 A-owner-reborrow-pool-ops ✅ R-GenCheck: `gen_new`, `gen_live` and `gen_free` through `mm: &mut &mut Pool[p;]` and `*mm` name `p`'s region (value 4)
// A borrow of a borrow local of an owner is an owner operand of the owner's brand (R-GenCheck clause 4, decision 711): the run follows both borrows to the pool.
//~ OUTCOME value 4
struct N: forget { v: Int }
fn main[al: Alloc, pa: Panic]() -> Int {
    let p = pool[al]();
    let m = &mut p;
    let mm = &mut m;
    let g = gen_new(mm, N { v: 4 });
    let live = gen_live(mm, g);
    let n = gen_free[pa](mm, g);
    let k = gen_live(*mm, g);
    destroy p;
    if live { if k { 0 } else { n.v } } else { 0 }
}

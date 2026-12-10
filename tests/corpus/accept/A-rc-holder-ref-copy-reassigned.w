// corpus.md §5.S.6 A-rc-holder-ref-copy-reassigned ✅ value 1: a `Ref` copy reassigned while `s = &*x` lives frees nothing: its target lives with its region, so no holder loan is taken (decision 7820)
// R-Loan clause 24 is of `Rc` and `Arc` payloads only; the region's exit under the borrow is R-Escape's.
//~ OUTCOME value 1
fn main[al: Alloc]() -> Int {
    let tr = tracked_arena[al]();
    let x = alloc_ref(tr, 1);
    let s = &*x;
    x = alloc_ref(tr, 2);
    let v = *s;
    destroy tr;
    v
}

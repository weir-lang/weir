// corpus.md §5.K.55 A-owner-reborrow-shadow-param ✅ R-Home: `let p = &mut p` shadows a borrowed tracked owner parameter with a borrow of it, and `alloc_ref(p, …)` and `Ref[p]` name the parameter's region through both borrows (value (), trace `w, d`)
// The checker names an owner operand's region by its type's brand through every borrow (`owner_brand`); the run read through one borrow only and stopped ill-formed (`p` is not a region owner), as native lowering left the borrow local unbranded (decision 711; found by mutation, `splice-stmt` on A-tracked-param-release-list).
//~ OUTCOME value ()
//~ TRACE w, d
struct D: destruct { n: Int } drop { event("d") }
struct W<T>: destruct { v: T } drop { event("w") }
fn put(p: &Tracked[D, W<Ref[p] Int>]) -> Unit {
    let x = alloc_ref(p, 1);
    let p = &mut p;
    let r = alloc_ref(p, D { n: 1 });
    let w = alloc_ref(p, W<Ref[p] Int> { v: x });
    ()
}
fn main[al: Alloc]() -> Unit {
    let u = tracked_arena[al]();
    put(&u);
    destroy u
}

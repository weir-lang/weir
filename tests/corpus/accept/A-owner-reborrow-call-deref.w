// corpus.md §5.K.55 A-owner-reborrow-call-deref ✅ R-Home: with `q = &mut p` and `p = &u`, `put(*q)`, `put(&**q)` and `alloc_ref(**q, …)` all name `u`'s region (value (), trace `d, d, d`)
// A call's owner argument and a built-in's owner operand reach the owner through any borrows and derefs (R-Home clause 6, decision 711): native lowering named a region only for `a`, `&a` and `*a`.
//~ OUTCOME value ()
//~ TRACE d, d, d
struct D: destruct { n: Int } drop { event("d") }
fn put(p: &Tracked[D]) -> Unit { let r = alloc_ref(p, D { n: 1 }); () }
fn main[al: Alloc]() -> Unit {
    let u: Tracked[D] = tracked_arena[al]();
    let p = &u;
    let q = &mut p;
    put(*q);
    put(&**q);
    let r = alloc_ref(**q, D { n: 2 });
    destroy u
}

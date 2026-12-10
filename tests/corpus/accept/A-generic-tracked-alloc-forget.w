// corpus.md §5.V A-generic-tracked-alloc-forget ✅ R-Escape
// For `T: forget`, `needs_drop(T)` is false (though `must_destroy(T)` holds because `T` may own a `Box`), so `alloc_ref(t, v: T)` on a tracked owner `t` does not add `v`'s borrow origins to `t`; for `Option<P>`, `needs_drop` is false and `dr.params` is empty.
//~ OUTCOME value ()
struct P: forget { x: Int }
fn alloc_forget_opt[alloc: Alloc](mk: fn(&Int) -> Option<P>) -> Unit {
    let t = tracked_arena[alloc]();
    { let x = 5; let r = alloc_ref(t, mk(&x)); () };
    destroy t
}
fn main[alloc: Alloc]() -> Unit {
    alloc_forget_opt[alloc](|p: &Int| -> Option<P> { Some<P>(P { x: *p }) })
}

// corpus.md §5.V R-generic-tracked-alloc-borrow ❌ R-Escape, R-RegionRef
// Because an abstract `T` (`destruct` by default) has `needs_drop(T) = true`, `alloc_ref(t, v: Option<T>)` on a tracked owner `t` adds `v`'s origins to `t`; when `v` borrows a block-local `x`, `t` cannot outlive `x` (R-Escape; borrow-liveness monitor when `t`'s release runs a destructor reading `*self.p`). `Option<U: forget>` has `needs_drop = false`, but `U` may be an `Arena`, whose release through its backing the tracked owner's release runs, so `t` depends on `v`'s origins too (decision 2942: `may_hold_owner`), besides R-RegionRef for `dr.params`.
//~ ERROR R-Escape @13
//~ ERROR R-RegionRef @13
//~ ERROR R-Escape @18
//~ ERROR R-RegionRef @18
//~ ERROR R-Escape @23
//~ UNCHECKED violation borrow-liveness
struct P: forget { x: Int }
struct R: destruct { p: &Int } drop { let v = *self.p; () }
fn alloc_forget_opt<T: forget drops {}>[alloc: Alloc](mk: fn(&Int) -> Option<T>) -> Unit {
    let t = tracked_arena[alloc]();
    { let x = 5; let r = alloc_ref(t, mk(&x)); () };
    destroy t
}
fn alloc_destruct_opt<T: drops {}>[alloc: Alloc](mk: fn(&Int) -> Option<T>) -> Unit {
    let t = tracked_arena[alloc]();
    { let x = 5; let r = alloc_ref(t, mk(&x)); () };
    destroy t
}
fn main[alloc: Alloc]() -> Unit {
    let t = tracked_arena[alloc]();
    { let x = 5; let r = alloc_ref(t, Some<R>(R { p: &x })); () };
    destroy t
}

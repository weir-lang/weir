// corpus.md §5.K.50 A-tracked-param-release-list ✅ R-RegionRef: `alloc_ref` through a borrowed tracked owner stores a value its parameter type lists, written with the parameter's region or `home`, and borrowing nothing (value (), trace `d, w`)
// (kills `src/check/builtins.rs:664:13: delete match arm ExprKind::Var(x) in Checker<'p>::owner_place_region`, `src/check/builtins.rs:748:16: delete ! in Checker<'p>::check_released_payload`, `src/check/builtins.rs:750:39: replace || with && in Checker<'p>::check_released_payload`, `src/check/builtins.rs:777:40: replace && with || in Checker<'p>::check_released_payload`, `src/check/builtins.rs:777:43: delete ! in Checker<'p>::check_released_payload`) `p` names the region its argument owns (R-Home clause 15). `W<Ref[p] Int>` in `put2`'s list is the stored `W<Ref[home] Int>` once `p` is written `home`; a payload that borrows nothing needs no bound owner to confine its origins.
//~ OUTCOME value ()
//~ TRACE d, w
struct D: destruct { n: Int } drop { event("d") }
struct W<T>: destruct { v: T } drop { event("w") }
fn put(p: &Tracked[D]) -> Unit { let r = alloc_ref(p, D { n: 1 }); () }
fn put2(p: &Tracked[W<Ref[p] Int>]) -> Unit { let x = alloc_ref(p, 1); let r = alloc_ref(p, W<Ref[p] Int> { v: x }); () }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    put(&t);
    destroy t;
    let u = tracked_arena[al]();
    put2(&u);
    destroy u
}

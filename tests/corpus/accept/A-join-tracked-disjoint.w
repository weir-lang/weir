// corpus.md §5.K.14 A-join-tracked-disjoint ✅ W-Type

// Borrows of tracked owners with disjoint release lists (`&Tracked[A]`, `&Tracked[B]`) join to a borrow of the union, though neither branch admits the other; the result fits `peek(r: &Tracked[A, B])` (value `()`, trace `a, b`). (kills `src/check/mod.rs:145:9: delete match arm (Ty::Owner(RegionClass::Tracked, x), Ty::Owner(RegionClass::Tracked, y)) in bound_ty`, `src/check/mod.rs:152:49: replace match guard m == n with false in bound_ty`, `src/check/mod.rs:152:51: replace == with != in bound_ty`)
//~ OUTCOME value ()
//~ TRACE a, b
struct A: destruct { x: Int } drop { event("a") }
struct B: destruct { x: Int } drop { event("b") }
fn peek(r: &Tracked[A, B]) -> Unit { () }
fn pick(c: Bool, p: &Tracked[A], q: &Tracked[B]) -> Unit {
    let r = if c { p } else { q };
    peek(r)
}
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let u = tracked_arena[al]();
    let x = alloc_ref(t, A { x: 1 });
    let z = alloc_ref(u, B { x: 2 });
    pick(coin(), &t, &u);
    destroy t;
    destroy u
}
//| fn pick(c: Bool, p: &Tracked[A], q: &Tracked[B]) -> Unit {
//|     let r = if c { p } else { q };
//|     peek(r)
//| }

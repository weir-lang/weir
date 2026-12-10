// corpus.md §5.K.14 A-join-tracked-rc ✅ W-Type

// `rc[al](p)` and `rc[al](q)` over `p: &Tracked[A]`, `q: &Tracked[B]` join to `Rc[_] &Tracked[A, B]` (value `()`, trace `a, b`). (kills `src/check/mod.rs:153:9: delete match arm (Ty::Rc(t), Ty::Rc(u)) in bound_ty`) `Rc`s of borrows of tracked owners with disjoint release lists join to an `Rc` of a borrow of the union.
//~ OUTCOME value ()
//~ TRACE a, b
struct A: destruct { x: Int } drop { event("a") }
struct B: destruct { x: Int } drop { event("b") }
fn peek[f: Free](r: Rc[_] &Tracked[A, B]) -> Unit { destroy r }
fn pick[al: Alloc, f: Free](c: Bool, p: &Tracked[A], q: &Tracked[B]) -> Unit {
    let r = if c { rc[al](p) } else { rc[al](q) };
    peek[f](r)
}
fn main[al: Alloc, fr: Free]() -> Unit {
    let t = tracked_arena[al]();
    let u = tracked_arena[al]();
    let x = alloc_ref(t, A { x: 1 });
    let z = alloc_ref(u, B { x: 2 });
    pick[al, fr](coin(), &t, &u);
    destroy t;
    destroy u
}
//| let r = if c { rc[al](p) } else { rc[al](q) };
//| peek[f](r)

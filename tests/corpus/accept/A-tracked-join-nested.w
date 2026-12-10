// corpus.md §5.L.17 A-tracked-join-nested ✅ W-Type

// An `if` over borrows of tracked owners has the covering release list in either arm order, so both results fit `peek` (value `()`, trace `b, a, a`; every coin path an outcome).
//~ OUTCOME value ()
//~ TRACE b, a, a
struct A: destruct { x: Int } drop { event("a") }
struct B: destruct { x: Int } drop { event("b") }
fn peek(r: &Tracked[A, B]) -> Unit { () }
fn pick(c: Bool, p: &Tracked[A, B], q: &Tracked[A]) -> Unit {
    peek(if c { p } else { q });
    peek(if c { q } else { p })
}
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let u = tracked_arena[al]();
    let x = alloc_ref(t, A { x: 1 });
    let y = alloc_ref(t, B { x: 2 });
    let z = alloc_ref(u, A { x: 3 });
    pick(coin(), &t, &u);
    destroy t;
    destroy u
}
//| fn peek(r: &Tracked[A, B]) -> Unit { () }
//| fn pick(c: Bool, p: &Tracked[A, B], q: &Tracked[A]) -> Unit {
//|     peek(if c { p } else { q });
//|     peek(if c { q } else { p })
//| }

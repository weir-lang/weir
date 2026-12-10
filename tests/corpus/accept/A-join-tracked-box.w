// corpus.md §5.K.14 A-join-tracked-box ✅ W-Type

// Boxes in `heap` holding tracked owners with disjoint release lists join to `Box[heap] Tracked[A, B]`. Only `new` makes a box, and only of a struct, so the branches are diverging calls on a path that never runs (value `()`). (kills `src/check/mod.rs:150:47: replace match guard r == q with false in bound_ty`, `src/check/mod.rs:150:49: replace == with != in bound_ty`)
//~ OUTCOME value ()
struct A: destruct { x: Int } drop { event("a") }
struct B: destruct { x: Int } drop { event("b") }
fn spin_a() -> Box[heap] Tracked[A] { loop {} }
fn spin_b() -> Box[heap] Tracked[B] { loop {} }
fn eat(b: Box[heap] Tracked[A, B]) -> Unit { loop {} }
fn pick(go: Bool, c: Bool) -> Unit {
    if go { let b = if c { spin_a() } else { spin_b() }; eat(b) } else { () }
}
fn main() -> Unit { pick(false, coin()) }
//| fn spin_a() -> Box[heap] Tracked[A] { loop {} }
//| fn spin_b() -> Box[heap] Tracked[B] { loop {} }
//| if go { let b = if c { spin_a() } else { spin_b() }; eat(b) } else { () }

// corpus.md §5.V R-mutex-dropped-unconsumed ❌ R-DropRow, R-Linear, W-ExplicitDrop
// `Mutex[T]` has `T`'s destruction kind, `owns_box`, `owns_cont`, `discard_abandons` and drop row (systems.md §5.3): dropping `m: Mutex[G]` without `destroy` is W-ExplicitDrop, destroying `Mutex[Box[_] N]` without `Free` in scope is R-DropRow, discarding a linear struct holding `Mutex[G]` is R-Linear, and a handler field `Mutex[Queue[Unit, once]]` must start fresh and be consumed. Unchecked, dropping `m` fires `explicit-drop`.
//~ ERROR R-DropRow @11
//~ ERROR R-Linear @12
//~ ERROR R-Linear @14
//~ ERROR W-ExplicitDrop @18
//~ UNCHECKED violation explicit-drop
struct N: forget { x: Int }
struct G: destruct { n: Int } drop { event("drop_g") }
struct LinM: linear { m: Mutex[G] }
fn bad_box(m: Mutex[Box[_] N]) -> Unit { destroy m }
fn bad_discard(x: LinM) -> Unit { discard x }
effect E { tail op nop() -> Unit; }
handler BadH(m: Mutex[Queue[Unit, once]]) for E {
    tail nop() { () }
}
fn main() -> Int {
    let m = mutex(G { n: 5 });
    0
}

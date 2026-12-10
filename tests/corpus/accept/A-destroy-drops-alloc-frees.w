// corpus.md §5.K.33 A-destroy-drops-alloc-frees ✅ a `drops` bound's `Alloc` frees the region it serves
// Was R-destroy-drops-alloc-not-free. `destroy[a] x` frees `x`'s storage in `_` through `a`, the `Alloc` that `U`'s `drops` bound names: `Alloc` includes `Free` (decision 637), and forming `Two<U>` checks no drop row (decision 642), which was the only remaining rejection.
//~ OUTCOME value ()
struct P: forget { x: Int }
struct Two<U>: destruct { b: Box[home] P, u: U }
fn d<U: drops {a}>[a: Alloc](x: Two<U>) -> Unit { destroy[a] x }
fn main() -> Unit { () }

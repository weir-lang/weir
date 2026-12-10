// corpus.md §5.V R-generic-unmet-obj ❌ W-ExplicitDrop
// Leaving a generic struct `G<T>` with user `drop` glue (or a generic wrapper holding a `destruct` object) unconsumed at scope exit fires the `explicit-drop` monitor in `unmet`.
//~ ERROR W-ExplicitDrop @8
//~ ERROR W-ExplicitDrop @10
//~ UNCHECKED violation explicit-drop
struct G<T: copy>: destruct { x: T } drop { event("drop") }
struct Wrap<T: linear>: forget { v: T }
fn drop_wrap() -> Unit { let wg = Wrap<G<Int>> { v: G<Int> { x: 1 } }; () }
fn main() -> Unit {
    let g = G<Int> { x: 1 };
    ()
}

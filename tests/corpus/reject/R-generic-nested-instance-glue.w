// corpus.md §5.V R-generic-nested-instance-glue ❌ W-ExplicitDrop
//~ ERROR W-ExplicitDrop @8
// `W<W<D>>` needs drop through the inner instance `W<D>` (W-ExplicitDrop clause 1).
//~ UNCHECKED violation explicit-drop
struct D: destruct { x: Int } drop { event("d") }
struct W<T>: destruct { v: T }
fn main() -> Int {
    let w = W<W<D>> { v: W<D> { v: D { x: 1 } } };
    w.v.v.x
}

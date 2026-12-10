// corpus.md §5.V R-generic-unmet-tracked ❌ W-ExplicitDrop
// Leaving a generic wrapper `Wrap<Tracked>` holding an unreleased `Tracked` owner unconsumed at scope exit fires the `explicit-drop` monitor in `unmet`.
//~ ERROR W-ExplicitDrop @7
//~ UNCHECKED violation explicit-drop
struct Wrap<T: linear>: forget { v: T }
fn main[alloc: Alloc]() -> Unit {
    let w = Wrap<Tracked> { v: tracked_arena[alloc]() };
    ()
}

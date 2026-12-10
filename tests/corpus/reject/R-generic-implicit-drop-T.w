// corpus.md §5.V R-generic-implicit-drop-T ❌ W-ExplicitDrop
// An abstract `T` is assumed to need destruction (`must_destroy(T)`), so leaving `x: T` unconsumed at scope end is W-ExplicitDrop (explicit-drop monitor when instantiated at `G`).
//~ ERROR W-ExplicitDrop @6
//~ UNCHECKED violation explicit-drop
struct G: destruct { n: Int } drop { event("drop") }
fn drop_t<T>(x: T) -> Unit { () }
fn main() -> Unit { drop_t<G>(G { n: 1 }) }

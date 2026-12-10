// corpus.md §5.T R-match-or-arm-drops-payload ❌ W-ExplicitDrop: each variant of an arm with several has its by-value `_` payloads judged, so one that must be destroyed is refused there

// `Pair`'s `G` would be dropped by the `_` of the shared arm without its destructor.
//~ ERROR W-ExplicitDrop @9
//~ UNCHECKED violation explicit-drop
struct G: destruct { n: Int } drop { event("drop") }
enum E: destruct { Pair(Int, G), Empty }
fn main() -> Int {
    match Pair(1, G { n: 1 }) { Empty | Pair(_, _) => 0 }
}

// corpus.md §5.T R-match-temp-destruct-rest ❌ W-ExplicitDrop
//~ ERROR W-ExplicitDrop @8
//~ UNCHECKED violation explicit-drop
struct N: forget { x: Int }
struct G: destruct { n: Int } drop { event("drop") }
enum E: destruct { Pair(N, G), Empty }
fn main() -> Int {
    match Pair(N { x: 4 }, G { n: 1 }) { Pair(a, _) => a.x, Empty => 0 }
}

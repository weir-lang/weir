// corpus.md §5.L.12 R-enum-infinite-generic-field ❌ W-Type
//~ ERROR W-Type @5
// `W<N>` stores `N` inline in its field `v`, so `N` holds itself by value (W-Type clause 5).
struct W<T: forget>: forget { v: T }
enum N: forget { Leaf(Int), Node(W<N>) }
fn main() -> Int { match Node(W<N> { v: Leaf(7) }) { Leaf(n) => n, Node(_) => 0 } }

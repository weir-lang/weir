// corpus.md §5.L.12 R-enum-infinite-mutex ❌ W-Type
//~ ERROR W-Type @4
// A `Mutex` cell stores its value inline, so `S` holds itself by value (W-Type clause 5).
enum S: forget { Leaf(Int), Node(Mutex[S]) }
fn main() -> Int { match Node(mutex(Leaf(1))) { Leaf(n) => n, Node(_) => 0 } }

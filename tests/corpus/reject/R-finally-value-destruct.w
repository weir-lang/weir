// corpus.md §5.M.2 R-finally-value-destruct ❌ W-ExplicitDrop

// The value of `finally` is dropped where the block ends; a destruct value needs `destroy` (explicit-drop monitor).
//~ ERROR W-ExplicitDrop @8
//~ UNCHECKED violation explicit-drop
struct G: destruct {} drop { event("drop:g") }
effect Get { tail op get() -> Int; }
handler H for Get { tail get() { 1 } finally { G {} } }
fn main() -> Int { with g = H { g.get() } }

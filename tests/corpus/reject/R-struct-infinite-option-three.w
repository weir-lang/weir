// corpus.md §5.L.12 R-struct-infinite-option-three ❌ W-Type
// Three structs in a ring, each holding the next through `Option`, all hold themselves by value (decision 11675).
//~ ERROR W-Type @6
//~ ERROR W-Type @7
//~ ERROR W-Type @8
struct A: forget { n: Option<B> }
struct B: forget { n: Option<C> }
struct C: forget { n: Option<A> }
fn main() -> Int { 0 }
//| struct A: forget { n: Option<B> }
//| struct B: forget { n: Option<C> }
//| struct C: forget { n: Option<A> }
//| fn main() -> Int { 0 }

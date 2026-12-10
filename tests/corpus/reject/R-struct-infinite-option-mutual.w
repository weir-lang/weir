// corpus.md §5.L.12 R-struct-infinite-option-mutual ❌ W-Type
// Two structs holding each other through `Option` hold themselves by value: an instance met again with other arguments is no cycle to cut (`Option<B>` inside `Option<C>`), so both are W-Type (decision 11675; accepted before it, and `weir build` panicked laying out the enum).
//~ ERROR W-Type @5
//~ ERROR W-Type @6
struct B: forget { n: Option<C> }
struct C: forget { n: Option<B> }
fn main() -> Int { 0 }
//| struct B: forget { n: Option<C> }
//| struct C: forget { n: Option<B> }
//| fn main() -> Int { 0 }

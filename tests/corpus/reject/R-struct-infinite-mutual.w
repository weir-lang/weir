// corpus.md §5.L.12 R-struct-infinite-mutual ❌ W-Type

// Two structs holding each other by value have no finite size.
//~ ERROR W-Type @6
//~ ERROR W-Type @7
struct A: forget { b: B }
struct B: forget { a: A }
fn f(x: A) -> Int { 0 }
fn main() -> Int { 0 }
//| struct A: forget { b: B }
//| struct B: forget { a: A }
//| fn f(x: A) -> Int { 0 }
//| fn main() -> Int { 0 }

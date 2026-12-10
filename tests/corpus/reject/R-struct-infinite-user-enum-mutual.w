// corpus.md §5.L.12 R-struct-infinite-user-enum-mutual ❌ W-Type
// Two structs holding each other through a user enum that stores its payload inline hold themselves by value (decision 11675).
//~ ERROR W-Type @6
//~ ERROR W-Type @7
enum Maybe<T>: forget { Nothing, Just(T) }
struct B: forget { n: Maybe<C> }
struct C: forget { n: Maybe<B> }
fn main() -> Int { 0 }
//| enum Maybe<T>: forget { Nothing, Just(T) }
//| struct B: forget { n: Maybe<C> }
//| struct C: forget { n: Maybe<B> }
//| fn main() -> Int { 0 }

// corpus.md §5.L.12 R-struct-infinite ❌ W-Type

// A struct holding itself by value has no finite size (W-Type).
//~ ERROR W-Type @5
struct S: forget { s: S }
fn main() -> Int { 0 }
//| struct S: forget { s: S }
//| fn main() -> Int { 0 }

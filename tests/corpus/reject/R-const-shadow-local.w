// corpus.md §5.W.16 R-const-shadow-local ❌ W-Name

// A local named like a `const` would make `N` mean two things in one body: a value or capability is never named like a `const`, as for a variant. Static only.
//~ ERROR W-Name @6
const N: Int = 3;
fn main() -> Int { let N = 4; N }
//| const N: Int = 3;
//| fn main() -> Int { let N = 4; N }

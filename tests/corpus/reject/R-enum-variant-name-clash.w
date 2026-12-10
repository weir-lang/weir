// corpus.md §5.T R-enum-variant-name-clash ❌ W-Name
//~ ERROR W-Name @4
struct A: forget {}
enum E: forget { A, B }
fn main() -> Int { 0 }

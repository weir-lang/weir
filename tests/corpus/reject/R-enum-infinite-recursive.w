// corpus.md §5.T R-enum-infinite-recursive ❌ W-Type
//~ ERROR W-Type @3
enum Bad: forget { Loop(Bad), Base }
fn main() -> Int { 0 }

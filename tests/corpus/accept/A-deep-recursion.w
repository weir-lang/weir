// corpus.md §5.K.2 A-deep-recursion ✅ (§4 categories)

// Recursion 1000 calls deep stays within the default call-depth bound: the result is a value, not inconclusive.
//~ OUTCOME value 2000
fn down(n: Int) -> Int { if n <= 0 { 0 } else { down(n -% 1) +% 1 } }
fn up(i: Int, n: Int) -> Int { if i > n { 0 } else { up(i +% 1, n) +% 1 } }
fn main() -> Int { down(1000) +% up(1, 1000) }
//| fn down(n: Int) -> Int { if n <= 0 { 0 } else { down(n - 1) + 1 } }

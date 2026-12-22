// corpus.md §5.W.16 R-const-shadow-for ❌ W-Name As R-const-shadow-local with a counted `for`'s binder. Static only: the body read the `const`, so the loop made 160 of 0, 1, 2 and 3 (decision 15984).
//~ ERROR W-Name @4
const N: Int = 40;
fn main() -> Int { let t = 0; for N in 0..4 { t = t +% N }; t }

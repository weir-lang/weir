// corpus.md §5.L.5 A-with-body-never-ends ✅ W-Type: a `with` every path of whose body leaves by `return` is `!`, whatever type the body's last expression has
// Native code gave the body function `E` to return and read a `Unit`'s from the call, a wrong return convention that crashed (decision 15983). Each way of the condition returns.
//~ OUTCOME value 4
enum E: forget copy { P(Int, i8), N }
effect G { tail op g(x: Int) -> Int; }
handler H(n: Int) for G { tail g(x: Int) { x } }
fn two(a: Int) -> E { with h = H(1) { if (if coin() { return P(1, 0i8) } else { true }) { return N } else { () }; N } }
fn main() -> Int { match two(5) { P(a, b) => a, N => 4 } }

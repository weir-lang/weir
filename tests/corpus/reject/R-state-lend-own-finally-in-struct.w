// corpus.md §5.S.2 R-state-lend-own-finally-in-struct ❌ R-HandOut, R-Loan: R-state-lend-own-finally-write with the result kept in a struct, `K { r: c.peek() }`, read as `*k.r`
// Found by proof (decision 8012's p5). The struct holds the result's loan of `self`'s state (decision 8050), which `self.x = 5` ends; the read through it is R-Loan.
//~ ERROR R-HandOut @9
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
struct K: forget { r: &Int }
effect Rd { tail op peek() -> &Int; }
handler S(mut x: Int) for Rd {
    tail peek() { &self.x }
    finally[c] { let k = K { r: c.peek() }; self.x = 5; let v = *k.r; () }
}
fn main() -> Unit { with h = S(1) { () } }

// corpus.md §5.D.1 R-loan-borrow-of-a-local-whose-own-borrow-ended ❌ R-Loan: `z` borrows `p` itself, which is there whether or not what `p` holds has ended, so the write to `p` ends it
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler S(k: Int, mut n: Int) for Rd shared { tail peek() { &self.k } tail bump() { self.n = 4 } }
fn f[e: Rd shared]() -> Int {
    let p = e.peek(); e.bump();
    let z = &p; p = &9; **z
}
fn main() -> Int { with h = S(2, 1) { f[h]() } }

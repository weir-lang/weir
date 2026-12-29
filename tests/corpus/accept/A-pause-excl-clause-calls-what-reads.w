// corpus.md §5.J A-pause-excl-clause-calls-what-reads ✅ a clause of an exclusive handler calls a function given a suspending op of an outer capability, which performs a `tail` one
// The clause takes no S edge while it holds its state (R-Loan clause 9), nor lets one out of a `tail` clause (R-Conform).
//~ OUTCOME value 1
effect Y { tail op read() -> Int; once op wait() -> Unit; linear op rest() -> Unit; }
handler H for Y {
    tail read() { 1 }
    once wait() cont k { resume k(()) }
    linear rest() cont k { resume k(()) }
}
effect Q { tail op q() -> Int; }
fn g[y: Y]() -> Int { y.read() }
handler K[y: Y](mut n: Int) for Q { tail q() { self.n = g[y](); self.n } }
fn f[y: Y]() -> Int within edges {A} { with q = K[y](0) { q.q() } }
fn main() -> Int { with y = H { f[y]() } }

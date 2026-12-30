// corpus.md §5.J A-pause-call-of-what-only-reads ✅ a function within `edges {A}` calls one that is given a suspending op and performs a `tail` one
// R-Call: a call takes an S edge only through an op its callee may pause through (`pauses`, decision 17005).
//~ OUTCOME value 1
effect Y { tail op read() -> Int; once op wait() -> Unit; linear op rest() -> Unit; }
handler H for Y {
    tail read() { 1 }
    once wait() cont k { resume k(()) }
    linear rest() cont k { resume k(()) }
}
fn g[y: Y]() -> Int { y.read() }
fn f[y: Y]() -> Int within edges {A} { g[y]() }
fn main() -> Int { with y = H { f[y]() } }

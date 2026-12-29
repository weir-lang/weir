// corpus.md §5.J R-pause-call-of-what-waits ❌ R-Residual: a function within `edges {A}` calls one that performs a `linear` op, which takes no A edge
// The callee's `pauses` fact names `rest`; its `aborts` fact names nothing. The suspension captures the limited call's frame.
//~ ERROR R-Residual @12
//~ UNCHECKED violation effect-row
effect Y { tail op read() -> Int; once op wait() -> Unit; linear op rest() -> Unit; }
handler H for Y {
    tail read() { 1 }
    once wait() cont k { resume k(()) }
    linear rest() cont k { resume k(()) }
}
fn g[y: Y]() -> Int { y.rest(); y.read() }
fn f[y: Y]() -> Int within edges {A} { g[y]() }
fn main() -> Int { with y = H { f[y]() } }

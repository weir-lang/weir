// corpus.md §5.J R-pause-conditional-glue-waits ❌ R-Residual: a call destroys its argument on one path alone, by glue that pauses
// The fact is of every path: what the callee may do.
//~ ERROR R-Residual @14
//~ UNCHECKED violation effect-row
effect Y { tail op read() -> Int; once op wait() -> Unit; linear op rest() -> Unit; }
handler H for Y {
    tail read() { 1 }
    once wait() cont k { resume k(()) }
    linear rest() cont k { resume k(()) }
}
struct S: destruct { n: Int } drop[y: Y] { y.rest() }
enum O: destruct { P(S), N }
fn g[y: Y](o: O) -> Int { match o { P(s) => { destroy s; 1 }, N => 0 } }
fn f[y: Y]() -> Int within edges {A} { g[y](P(S { n: 1 })) }
fn main() -> Int { with y = H { f[y]() } }

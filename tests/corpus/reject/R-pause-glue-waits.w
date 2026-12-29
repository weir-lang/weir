// corpus.md §5.J R-pause-glue-waits ❌ R-Residual: a `destroy` runs glue that pauses
//~ ERROR R-Residual @11
//~ UNCHECKED violation effect-row
effect Y { tail op read() -> Int; once op wait() -> Unit; linear op rest() -> Unit; }
handler H for Y {
    tail read() { 1 }
    once wait() cont k { resume k(()) }
    linear rest() cont k { resume k(()) }
}
struct S: destruct { n: Int } drop[y: Y] { y.rest() }
fn f[y: Y]() -> Int within edges {A} { let s = S { n: 1 }; destroy s; 1 }
fn main() -> Int { with y = H { f[y]() } }

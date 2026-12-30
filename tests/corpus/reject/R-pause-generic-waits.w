// corpus.md §5.J R-pause-generic-waits ❌ R-Residual: a generic function that pauses does so at each instance
//~ ERROR R-Residual @11
//~ UNCHECKED violation effect-row
effect Y { tail op read() -> Int; once op wait() -> Unit; linear op rest() -> Unit; }
handler H for Y {
    tail read() { 1 }
    once wait() cont k { resume k(()) }
    linear rest() cont k { resume k(()) }
}
fn g<T: copy>[y: Y](a: T, b: T) -> T { y.rest(); if y.read() < 1 { a } else { b } }
fn f[y: Y]() -> Int within edges {A} { g<Int>[y](1, 2) }
fn main() -> Int { with y = H { f[y]() } }

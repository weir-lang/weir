// corpus.md §5.J R-pause-type-parameter-glue-waits ❌ R-Residual: a call destroys a value of a type parameter with a capability that may pause: glue that is not seen counts every op
// The callee's own `destroy` sees no glue, so its `pauses` fact holds each suspending op of what `drops` names (R-TypeBound clause 11).
//~ ERROR R-Residual @13
//~ UNCHECKED violation effect-row
effect Y { tail op read() -> Int; once op wait() -> Unit; linear op rest() -> Unit; }
handler L for Y {
    tail read() { 1 }
    linear wait() cont k { resume k(()) }
    linear rest() cont k { resume k(()) }
}
struct S: destruct { n: Int } drop[y: Y] { y.rest() }
fn g<T: destruct drops {y}>[y: Y {wait: linear}](t: T) -> Int { destroy t; 1 }
fn f[y: Y {wait: linear}]() -> Int within edges {A} { g<S>[y](S { n: 1 }) }
fn main() -> Int { with y = L { f[y]() } }

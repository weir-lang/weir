// corpus.md §5.J A-pause-glue-reads ✅ a `destroy` runs glue that is given a suspending op and performs a `tail` one: no S edge
// Glue is read as a callee is (R-Call clause 2).
//~ OUTCOME value 1
effect Y { tail op read() -> Int; once op wait() -> Unit; linear op rest() -> Unit; }
handler H for Y {
    tail read() { 1 }
    once wait() cont k { resume k(()) }
    linear rest() cont k { resume k(()) }
}
struct S: destruct { n: Int } drop[y: Y] { let n = y.read(); () }
fn f[y: Y]() -> Int within edges {A} { let s = S { n: 1 }; destroy s; 1 }
fn main() -> Int { with y = H { f[y]() } }

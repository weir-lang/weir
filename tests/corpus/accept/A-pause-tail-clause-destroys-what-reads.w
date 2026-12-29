// corpus.md §5.J A-pause-tail-clause-destroys-what-reads ✅ a `tail` clause ends a value whose glue performs only the `tail` op of what it is given
//~ OUTCOME value 1
effect Y { tail op read() -> Int; once op wait() -> Unit; linear op rest() -> Unit; }
handler H for Y {
    tail read() { 1 }
    once wait() cont k { resume k(()) }
    linear rest() cont k { resume k(()) }
}
struct S: destruct { n: Int } drop[y: Y] { let n = y.read(); () }
effect Q { tail op q() -> Int; }
handler K[y: Y] for Q { tail q() { let s = S { n: 1 }; destroy s; 1 } }
fn main() -> Int { with y = H { with q = K[y] { q.q() } } }

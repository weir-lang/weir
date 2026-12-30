// corpus.md §5.J A-pause-finally-hands-on-what-only-reads ✅ as A-pause-finally-hands-its-own-op-on-that-reads, of a handler without state
// Inside W₃: check₂ certifies it only at bounds without the ops `g` never pauses through (model/certify-test.sh).
//~ OUTCOME value 3
effect P { once op park() -> Unit; tail op clear() -> Unit; }
fn g[p: P]() -> Unit { p.clear() }
handler K for P {
    once park() cont k { resume k(()) }
    tail clear() { () }
    finally[p] { g[p]() }
}
fn main() -> Int { with p = K { p.park() }; 3 }

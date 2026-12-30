// corpus.md §5.J R-pause-lock-callback-calls-what-waits ❌ R-Envelope: code under a lock calls a function that pauses
//~ ERROR R-Envelope @11
//~ UNCHECKED outcome
effect Y { tail op read() -> Int; once op wait() -> Unit; linear op rest() -> Unit; }
handler H for Y {
    tail read() { 1 }
    once wait() cont k { resume k(()) }
    linear rest() cont k { resume k(()) }
}
fn g[y: Y]() -> Int { y.rest(); y.read() }
fn f[y: Y, l: Lock](m: &Mutex[Int]) -> Int { l.with_lock(m, |v: &mut Int| -> Int { g[y]() }) }
fn main[l: Lock]() -> Int { let m = mutex(0); with y = H { f[y, l](&m) } }

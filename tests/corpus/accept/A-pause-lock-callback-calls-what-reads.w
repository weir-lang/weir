// corpus.md §5.J A-pause-lock-callback-calls-what-reads ✅ code under a lock calls a function given a suspending op, which performs a `tail` one
//~ OUTCOME value 1
effect Y { tail op read() -> Int; once op wait() -> Unit; linear op rest() -> Unit; }
handler H for Y {
    tail read() { 1 }
    once wait() cont k { resume k(()) }
    linear rest() cont k { resume k(()) }
}
fn g[y: Y]() -> Int { y.read() }
fn f[y: Y, l: Lock](m: &Mutex[Int]) -> Int { l.with_lock(m, |v: &mut Int| -> Int { g[y]() }) }
fn main[l: Lock]() -> Int { let m = mutex(0); with y = H { f[y, l](&m) } }

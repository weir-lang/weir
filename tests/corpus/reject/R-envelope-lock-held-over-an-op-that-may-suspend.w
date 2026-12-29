// corpus.md §5.K.208 R-envelope-lock-held-over-an-op-that-may-suspend ❌ R-Envelope: the callback of `with_lock` calls a function that performs a `linear` op of `Y`, which may suspend, while the lock is held
// Found by breaking the self-hosted check: with a mutant of `taken` (envelope.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Envelope @12
//~ UNCHECKED outcome
effect Y { tail op read() -> Int; once op wait() -> Unit; linear op rest() -> Unit;}
handler H for Y {
    tail read() { 0}
    once wait() cont k { resume k(()) }
    linear rest() cont k { resume k(()) }
}
fn g[y: Y]() -> Int { y.rest(); y.read() }
fn f[y: Y, l: Lock](m: &Mutex[Int]) -> Int { l.with_lock(m, |v: &mut Int| -> Int { g[y]() }) }
fn main[l: Lock]() -> Int { let m = mutex(0); with y = H { f[y, l](&m) } }

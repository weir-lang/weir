// corpus.md §5.J R-pause-lock-callee-schedules ❌ R-Envelope: code under a lock calls a function that suspends to a handler of its own: no S edge leaves it, and it is a scheduling point
// The callee is given `y`, by which it only reads: what it is given does not say that it schedules.
//~ ERROR R-Envelope @14
//~ UNCHECKED outcome
effect Y { tail op read() -> Int; linear op rest() -> Unit; }
effect E { linear op go() -> Unit; }
handler H for Y shared { tail read() { 1 } linear rest() cont k { resume k(()) } }
handler K for E { linear go() cont k { resume k(()) } }
fn f[y: Y]() -> Int { with e = K { e.go(); y.read() } }
fn main[lk: Lock]() -> Int {
    with y = H {
        let m: Mutex[Int] = mutex(1);
        let r =
            lk.with_lock(&m, |v: &mut Int| -> Int { f[y]() });
        r
    }
}

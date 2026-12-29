// corpus.md §5.J R-pause-named-closure-waits-under-a-lock ❌ R-Envelope: a closure called by name under a lock pauses through what it is given
//~ ERROR R-Envelope @9
//~ UNCHECKED outcome
effect Y { tail op read() -> Int; linear op rest() -> Unit; }
handler H for Y shared { tail read() { 1 } linear rest() cont k { resume k(()) } }
fn main[lk: Lock]() -> Int {
    with c = H {
        let m: Mutex[Int] = mutex(1);
        lk.with_lock(&m, |v: &mut Int| -> Int { let g = fn[y: Y] || -> Int { y.rest(); 1 }; g[c]() })
    }
}

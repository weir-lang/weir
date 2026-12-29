// corpus.md §5.J A-pause-named-closure-reads-under-a-lock ✅ a closure called by name under a lock goes by its body: given a suspending op, it performs a `tail` one
// So it does in a `tail` clause and within `edges {A}` (R-Call clause 3).
//~ OUTCOME value 3
effect Y { tail op read() -> Int; linear op rest() -> Unit; }
effect G { tail op go() -> Int; }
handler H for Y shared { tail read() { 1 } linear rest() cont k { resume k(()) } }
handler K[c: Y] for G shared { tail go() { let g = fn[y: Y] || -> Int { y.read() }; g[c]() } }
fn site[c: Y]() -> Int within edges {A} { let g = fn[y: Y] || -> Int { y.read() }; g[c]() }
fn main[lk: Lock]() -> Int {
    with c = H {
        let m: Mutex[Int] = mutex(1);
        let a = lk.with_lock(&m, |v: &mut Int| -> Int { let g = fn[y: Y] || -> Int { y.read() }; g[c]() });
        let b = with q = K[c] { q.go() };
        a +% b +% site[c]()
    }
}

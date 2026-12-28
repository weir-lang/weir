// corpus.md §5.K.67 R-escape-op-lends-through-a-mutex-parameter ❌ R-Escape: an op puts in the mutex it is handed an `&mut` its handler holds, so what the code then stores through the payload lies in what the capability lends, as through an out-parameter (R-Store clause 15; decision 16979)
//~ ERROR R-Escape @20
//~ UNCHECKED violation borrow-liveness
effect E { tail op fill(o: &Mutex[&mut &Int]) -> Unit; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free, l: Lock](k: Box[_] &mut &Int) for E {
    tail fill(o: &Mutex[&mut &Int]) { let q = reb(*self.k); l.with_lock(o, |s: &mut &mut &Int| -> Unit { *s = q }) }
    tail rd() { ***self.k }
    finally { let b = self.k; destroy b }
}
fn put[e: E, l: Lock](p: &Int) -> Unit {
    let d = p;
    let m = mutex<&mut &Int>(&mut d);
    e.fill(&m);
    l.with_lock(&m, |s: &mut &mut &Int| -> Unit { **s = p })
}
fn main[al: Alloc, fr: Free, l: Lock]() -> Int {
    let z = 1;
    let r = &z;
    with h = H[fr, l](new[al] (&mut r)) { { let x = 5; put[h, l](&x); 0 }; let y = 9; h.rd() }
}

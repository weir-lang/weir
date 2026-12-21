// corpus.md §5.K R-store-cap-state-lent-lock ❌ R-Escape, R-Loan: `G` lends `&Mutex[Option<&Int>]` of main's `m`; `f` locks it and stores `rd.peek()`, a borrow of `S`'s state, in its payload; main reads the payload after `s` ended.
// A lent `Lock` position is lent storage, where a supplied capability's state lands where the payload's type can hold a borrow of what it lends (R-Store clause 15; decisions 15462, 15466).
//~ ERROR R-Escape @20
//~ ERROR R-Escape @21
//~ ERROR R-Loan @20
//~ UNCHECKED violation object-liveness
// --- shared setup ---
effect Rd { tail op peek() -> &Int; }
handler S(k: Int) for Rd { tail peek() { &self.k } }
effect G { tail op get() -> &Mutex[Option<&Int>]; }
handler H(k: &Mutex[Option<&Int>]) for G { tail get() { self.k } }
fn f[rd: Rd, g: G, Lock: Lock]() -> Int {
    let p = rd.peek();
    let mx = g.get();
    Lock.with_lock(mx, |o: &mut Option<&Int>| -> Unit { let old = replace(o, Some<&Int>(p)); destroy old; });
    0
}
fn main[Lock: Lock]() -> Int {
    let m = mutex<Option<&Int>>(None<&Int>());
    with h = H(&m) { with s = S(4) { f[s, h, Lock]() }; 0 };
    Lock.with_lock(&m, |o: &mut Option<&Int>| -> Int { match *o { Some(p) => *p, None => 0 } })
}

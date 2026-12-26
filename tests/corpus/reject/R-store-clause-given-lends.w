// corpus.md §5.L.4 R-store-clause-given-lends ❌ R-Loan: a clause stores in the mutex it is handed what a capability its handler was given lends, a borrow of `n`; the mutex is reached by the field of a handler between
// What a handler was given it may store as what its fields borrow (R-Store clause 17, decision 16570; found in review).
//~ ERROR R-Loan @16
//~ UNCHECKED violation frozen-referent
effect Go { tail op go() -> Unit; }
effect Gi { tail op gi() -> &Int; }
handler HGi(p: &Int) for Gi { tail gi() { self.p } }
fn rdm[l: Lock](m: &Mutex[Option<&Int>]) -> Int { l.with_lock(&*m, |o: &mut Option<&Int>| -> Int { match *o { Some(r) => *r, None => 0 } }) }
effect G<T> { tail op pu(x: &T) -> Unit; }
handler H[l: Lock, gi: Gi] for G<Mutex[Option<&Int>]> { tail pu(x: &Mutex[Option<&Int>]) { let k = gi.gi(); l.with_lock(&*x, |o: &mut Option<&Int>| -> Unit { *o = Some<&Int>(k); }) } }
handler K<T>[g: G<T>](t: &T) for Go { tail go() { g.pu(self.t) } }
fn main[l: Lock]() -> Int {
    let z = 0; let n = 5; let nn = &n; let c: Mutex[Option<&Int>] = mutex<Option<&Int>>(None<&Int>());
    with gi = HGi(&n) { with h = H[l, gi] { with q = K<Mutex[Option<&Int>]>[h](&c) { q.go() } }; };
    n = 7;
    let r9 = rdm[l](&c);
    r9
}

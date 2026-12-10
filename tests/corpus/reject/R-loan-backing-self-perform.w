// corpus.md §5.K.155 R-loan-backing-self-perform ❌ R-Bound, R-Loan: drop glue (of a concrete arena field, of a `T` field at `T = Arena`) or a `finally` hands the arena it holds in `self` to `k.u`, whose clause holds `k` while the arena's backing `Tr2[al, k]` performs on it
// Decision 2966 (hole). Handler code left an owner argument's unseen backing to the perform that handed it, but a field or glue's `self` was handed by a `with` or a destruction. Glue now records `loan of k across the backing of self`, checked at the destruction; a `finally` or clause performing with a field owner meets the hold where it runs, blamed on the receiver (`k: shared`). Receiver-loan monitor.
//~ ERROR R-Bound @37
//~ ERROR R-Loan @22
//~ ERROR R-Loan @30
//~ UNCHECKED violation receiver-loan
effect Use<T> { tail op u(x: T) -> Int; tail op pk() -> Int; }
handler K(mut n: Int) for Use<Arena> { tail u(x: Arena) { let q = &self.n; destroy x; *q } tail pk() { self.n } }
handler Tr2[up: Alloc, k: Use<Arena>] for Alloc region up {
    tail alloc(l: Layout) { let r = k.pk(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = k.pk(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct W: destruct { a: Arena } drop[k: Use<Arena>] { let a = self.a; let z = k.u(a); () }
struct G<T: forget>: destruct { v: T } drop[k: Use<T>] { let z = k.u(self.v); () }
effect Go { tail op go() -> Int; }
handler H[k: Use<Arena>](a: Arena) for Go { tail go() { 1 } finally { let a = self.a; let z = k.u(a); () } }
fn glue[al: Alloc]() -> Int {
    with k = K(1) { with t2 = Tr2[al, k] {
        let a = arena[t2](); with a { let b = rc[a.alloc](5); destroy b };
        let w = W { a: a };
        destroy[k] w;
        0
    } }
}
fn generic_glue[al: Alloc]() -> Int {
    with k = K(1) { with t2 = Tr2[al, k] {
        let a = arena[t2](); with a { let b = rc[a.alloc](5); destroy b };
        let g = G<Arena> { v: a };
        destroy[k] g;
        0
    } }
}
fn field[al: Alloc]() -> Int {
    with k = K(1) { with t2 = Tr2[al, k] {
        let a = arena[t2](); with a { let b = rc[a.alloc](5); destroy b };
        with h = H[k](a) { h.go() }
    } }
}
fn main[al: Alloc]() -> Int { glue[al]() +% generic_glue[al]() +% field[al]() }

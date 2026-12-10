// corpus.md §5.K.155 R-loan-backing-perform-reenters ❌ R-Loan: `k.u(a)` hands its clause an arena over `Tr2[al, k]`, whose clauses perform on `k` while `u`'s clause holds its receiver, directly or through two forwarding handlers
// Decision 2963 (hole). At a perform, the backings the arguments bring are met with the hold of the clause on its receiver and on its Δ_inst, to which it may hand the argument on: `f2`'s Δ_inst reaches `k` through `f1`, so `forwarded` is met at `f2.u(a)`. Receiver-loan monitor.
//~ ERROR R-Loan @17
//~ ERROR R-Loan @23
//~ UNCHECKED violation receiver-loan
effect Use { tail op u(x: Arena) -> Int; tail op pk() -> Int; }
handler K(mut n: Int) for Use { tail u(x: Arena) { let q = &self.n; destroy x; *q } tail pk() { self.n } }
handler Tr2[up: Alloc, k: Use] for Alloc region up {
    tail alloc(l: Layout) { let r = k.pk(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = k.pk(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
handler Fwd[k: Use] for Use { tail u(x: Arena) { k.u(x) } tail pk() { k.pk() } }
fn direct[al: Alloc]() -> Int {
    with k = K(1) { with t2 = Tr2[al, k] {
        let a = arena[t2](); with a { let b = rc[a.alloc](5); destroy b };
        k.u(a)
    } }
}
fn forwarded[al: Alloc]() -> Int {
    with k = K(1) { with f1 = Fwd[k] { with f2 = Fwd[f1] { with t2 = Tr2[al, k] {
        let a = arena[t2](); with a { let b = rc[a.alloc](5); destroy b };
        f2.u(a)
    } } } }
}
fn main[al: Alloc]() -> Int { direct[al]() +% forwarded[al]() }

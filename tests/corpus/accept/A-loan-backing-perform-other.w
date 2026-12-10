// corpus.md §5.K.155 A-loan-backing-perform-other ✅ R-loan-backing-perform-reenters's neighbour: the arenas are over `Tr2[al, k2]`, another instance, and over the root's `Alloc`, handed directly or through two forwarding handlers
// Decision 2963. No backing enters `k` (value 3).
//~ OUTCOME value 3
effect Use { tail op u(x: Arena) -> Int; tail op pk() -> Int; }
handler K(mut n: Int) for Use { tail u(x: Arena) { let q = &self.n; destroy x; *q } tail pk() { self.n } }
handler Tr2[up: Alloc, k: Use] for Alloc region up {
    tail alloc(l: Layout) { let r = k.pk(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = k.pk(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
handler Fwd[k: Use] for Use { tail u(x: Arena) { k.u(x) } tail pk() { k.pk() } }
fn main[al: Alloc]() -> Int {
    with k = K(1) { with k2 = K(2) { with t2 = Tr2[al, k2] {
        let a = arena[t2](); with a { let b = rc[a.alloc](5); destroy b };
        let a2 = arena[al](); with a2 { let b = rc[a2.alloc](5); destroy b };
        let a3 = arena[t2](); with a3 { let b = rc[a3.alloc](5); destroy b };
        let n = with f1 = Fwd[k] { with f2 = Fwd[f1] { f2.u(a3) } };
        k.u(a) +% k.u(a2) +% n
    } } }
}

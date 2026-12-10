// corpus.md §5.K.155 A-loan-backing-self-perform-other ✅ R-loan-backing-self-perform's neighbour: the glue's arenas are over the root's `Alloc` or `Tr2[al, k2]`, `G<Int>` holds no owner, and the `finally`'s `k` is a `shared` instance
// Decision 2966. The destruction checks the glue's record against what the destroyed value brings (value 3).
//~ OUTCOME value 3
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
handler KS(n: Int) for Use<Arena> shared { tail u(x: Arena) { let q = &self.n; destroy x; *q } tail pk() { self.n } }
handler KI(mut n: Int) for Use<Int> { tail u(x: Int) { let q = &self.n; *q +% x } tail pk() { self.n } }
fn main[al: Alloc]() -> Int {
    let n = with k = K(1) { with k2 = K(2) { with t2 = Tr2[al, k2] {
        let a = arena[al](); with a { let b = rc[a.alloc](5); destroy b };
        let w = W { a: a };
        destroy[k] w;
        let a2 = arena[t2](); with a2 { let b = rc[a2.alloc](5); destroy b };
        let g = G<Arena> { v: a2 };
        destroy[k] g;
        1
    } } };
    let m = with k = KI(1) { let g = G<Int> { v: 2 }; destroy[k] g; 1 };
    let f = with k = KS(1) { with t2 = Tr2[al, k] {
        let a = arena[t2](); with a { let b = rc[a.alloc](5); destroy b };
        with h = H[k](a) { h.go() }
    } };
    n +% m +% f
}

// corpus.md §5.K.155 A-loan-backing-carried-closure-ended ✅ R-loan-backing-carried-closure's neighbour: the arenas are over the root's `Alloc` or over `Tr2[al, k2]`, another instance, the borrow is read before the callback runs, or `p` and `k` are `shared` instances for handler code; a clause hands a closure using its op argument to its Δ_inst's op (the perform met that backing); the arena the closure uses is over `al`
// Decision 3351. A backing over `al` or another instance enters nothing the loans hold, a borrow read first is dead where the closure runs, and handler code's in-place report asks only that the receiver be `shared` (value 26).
//~ OUTCOME value 26
effect Peek { tail op peek() -> &Int; }
handler P(n: Int, mut b: Int) for Peek { tail peek() { &self.n } }
handler PS(n: Int) for Peek shared { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct V: forget copy { x: Int }
fn h[p: Peek](g: fn() -> Int) -> Int { let q = p.peek(); let n = g(); n +% *q }
fn first[p: Peek](g: fn() -> Int) -> Int { let q = p.peek(); let m = *q; let n = g(); n +% m }
fn id(g: fn() -> Int) -> Int { g() }
fn callee[p: Peek](x: Arena) -> Int { let n = h[p](|| -> Int { let r = alloc_ref(x, V { x: 1 }); r.x }); destroy x; n }
fn own[p: Peek](x: Arena) -> Int { let n = with x { let q = p.peek(); let m = id(|| -> Int { let b = rc[x.alloc](5); let v = *b; destroy b; v }); m +% *q }; destroy x; n }
fn nested[p: Peek](x: Arena) -> Int { let n = h[p](|| -> Int { id(|| -> Int { let r = alloc_ref(x, V { x: 1 }); r.x }) }); destroy x; n }
struct WG: destruct { a: Arena } drop[p: Peek] { let a = self.a; let n = h[p](|| -> Int { let r = alloc_ref(a, V { x: 1 }); r.x }); destroy a }
effect Go { tail op go() -> Int; }
handler HC[p: Peek](a: Arena) for Go { tail go() { h[p](|| -> Int { let r = alloc_ref(self.a, V { x: 1 }); r.x }) } finally { let a = self.a; destroy a } }
handler HF[p: Peek](a: Arena) for Go { tail go() { 1 } finally { let n = h[p](|| -> Int { let r = alloc_ref(self.a, V { x: 1 }); r.x }); let a = self.a; destroy a } }
effect Use { tail op u(g: fn() -> Int) -> Int; tail op pk() -> Int; }
handler K(mut n: Int) for Use { tail u(g: fn() -> Int) { g() } tail pk() { self.n } }
handler Tr2[up: Alloc, k: Use] for Alloc region up {
    tail alloc(l: Layout) { let r = k.pk(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = k.pk(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn perform[k: Use](x: Arena) -> Int { let n = k.u(|| -> Int { let r = alloc_ref(x, V { x: 1 }); r.x }); destroy x; n }
fn performed[p: Peek, k: Use](x: Arena) -> Int { let n = with x { let q = p.peek(); let m = k.u(|| -> Int { let b = rc[x.alloc](5); let v = *b; destroy b; v }); m +% *q }; destroy x; n }
fn early[p: Peek](x: Arena) -> Int { let n = first[p](|| -> Int { let r = alloc_ref(x, V { x: 1 }); r.x }); destroy x; n }
handler HE[k: Use](a: Arena) for Go { tail go() { k.u(|| -> Int { let r = alloc_ref(self.a, V { x: 1 }); r.x }) } finally { let a = self.a; destroy a } }
handler KS(n: Int) for Use shared { tail u(g: fn() -> Int) { g() } tail pk() { self.n } }
effect Run { tail op run(g: fn() -> Int) -> Int; }
handler E for Run { tail run(g: fn() -> Int) { g() } }
effect U2 { tail op u(x: Arena) -> Int; }
handler KE[e: Run] for U2 { tail u(x: Arena) { let n = e.run(|| -> Int { let r = alloc_ref(x, V { x: 1 }); r.x }); destroy x; n } }
fn two[p: Peek](x1: Arena, x2: Arena) -> Int { destroy x1; let n = h[p](|| -> Int { let r = alloc_ref(x2, V { x: 1 }); r.x }); destroy x2; n }
fn main[al: Alloc]() -> Int {
    let n = with p = P(1, 0) { with t = Tr[al, p] {
        let n1 = callee[p](arena[al]());
        let n2 = own[p](arena[al]());
        let n3 = nested[p](arena[al]());
        let w = WG { a: arena[al]() }; destroy[p] w;
        let n6 = with k = K(1) { performed[p, k](arena[al]()) };
        let n7 = early[p](arena[t]());
        n1 +% n2 +% n3 +% n6 +% n7
    } };
    let s = with p = PS(1) { with t = Tr[al, p] {
        let n4 = with c = HC[p](arena[t]()) { c.go() };
        let n5 = with c = HF[p](arena[t]()) { c.go() };
        n4 +% n5
    } };
    let m = with k = K(1) { with k2 = K(2) { with t2 = Tr2[al, k2] { perform[k](arena[t2]()) } } };
    let e = with k = KS(1) { with t2 = Tr2[al, k] { with h = HE[k](arena[t2]()) { h.go() } } };
    let o = with r = E { with k = KE[r] { k.u(arena[al]()) } };
    let w = with p = P(1, 0) { with t = Tr[al, p] { two[p](arena[t](), arena[al]()) } };
    n +% s +% m +% e +% o +% w
}

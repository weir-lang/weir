// corpus.md §5.K.155 A-loan-backing-instance-pair-other ✅ R-loan-backing-instance-pair's neighbour: the arena field is over the root's `Alloc`
// Decision 3352. Entering the instance runs a backing that enters no instance the borrow holds (value 12).
//~ OUTCOME value 12
effect Peek { tail op peek() -> &Int; }
handler P(n: Int, mut b: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct V: forget copy { x: Int }
effect Go { tail op go() -> Int; }
handler HA(a: Arena) for Go { tail go() { let r = alloc_ref(self.a, V { x: 5 }); r.x } finally { let a = self.a; destroy a } }
fn g[p: Peek, k: Go]() -> Int { let q = p.peek(); let m = k.go(); m +% *q }
effect Use { tail op u() -> Int; }
handler KU[p: Peek, k: Go] for Use { tail u() { let q = p.peek(); let m = k.go(); m +% *q } }
fn main[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let n1 = with h = HA(arena[al]()) { g[p, h]() };
        let n2 = with h = HA(arena[al]()) { with u = KU[p, h] { u.u() } };
        n1 +% n2
    } }
}

// corpus.md §5.K.155 A-loan-backing-carried-instance-ended ✅ R-loan-backing-carried-instance's neighbour: every arena is over the root's `Alloc`
// Decision 3351. The carried backing enters no instance a borrow holds (value 24).
//~ OUTCOME value 24
effect Peek { tail op peek() -> &Int; }
handler P(n: Int, mut b: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct V: forget copy { x: Int }
effect Use { tail op u() -> Int; }
handler KA[a: Alloc] for Use { tail u() { let b = rc[a](5); let v = *b; destroy b; v } }
handler KAP[a: Alloc, p: Peek] for Use { tail u() { let q = p.peek(); let b = rc[a](5); let v = *b; destroy b; v +% *q } }
handler HA(a: Arena) for Use { tail u() { let r = alloc_ref(self.a, V { x: 5 }); r.x } finally { let a = self.a; destroy a } }
fn g[p: Peek, a: Alloc]() -> Int { let q = p.peek(); let b = rc[a](5); let v = *b; destroy b; v +% *q }
fn region_callee[p: Peek](x: Arena) -> Int { let n = with x { g[p, x.alloc]() }; destroy x; n }
fn region_inst[p: Peek](x: Arena) -> Int { let n = with x { with k = KA[x.alloc] { let q = p.peek(); let m = k.u(); m +% *q } }; destroy x; n }
fn region_clause[p: Peek](x: Arena) -> Int { let n = with x { with k = KAP[x.alloc, p] { k.u() } }; destroy x; n }
fn field[p: Peek](x: Arena) -> Int { with k = HA(x) { let q = p.peek(); let m = k.u(); m +% *q } }
fn main[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let n1 = region_callee[p](arena[al]());
        let n2 = region_inst[p](arena[al]());
        let n3 = region_clause[p](arena[al]());
        let n4 = field[p](arena[al]());
        n1 +% n2 +% n3 +% n4
    } }
}

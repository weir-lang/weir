// corpus.md §5.K.4 A-state-owner-backing-loan-ended ✅
// As R-state-owner-backing-loan (without the helper, outside the native slice) with `p`'s state read before each entry and `r` dead after it, and a handler whose clause uses no owner of its state (`Kn`), entered while `r` is live: only the clauses or `finally` that use a state owner enter its backing (decision 708). Value 5.
//~ OUTCOME value 5
effect Peek { tail op peek() -> &Int; }
handler P(n: Int, mut b: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect E { tail op e() -> Unit; }
handler Ka(o: Arena) for E { tail e() { let q = alloc_ref(self.o, array_repeat(0u8, 8192)); () } finally { let o = self.o; forget o } }
handler Kp(nodes: Pool) for E { tail e() { let g = gen_new(self.nodes, 5); () } finally { let n = self.nodes; destroy n } }
handler Kf(nodes: Pool) for E { tail e() { () } finally { let g = gen_new(self.nodes, 5); let n = self.nodes; destroy n } }
handler Kn(nodes: Pool) for E { tail e() { () } finally { let n = self.nodes; destroy n } }
fn arena_field[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let a = arena[t](); with a { let x = rc[a.alloc](5); destroy x; };
        with k = Ka(a) { let y = { let r = p.peek(); *r }; k.e(); y }
    } }
}
fn pool_field[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        with k = Kp(pool[t]()) { let y = { let r = p.peek(); *r }; k.e(); y }
    } }
}
fn finally_field[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let q = pool[t]();
        let y = { let r = p.peek(); *r };
        let v = with k = Kf(q) { k.e(); 1 };
        y +% v
    } }
}
fn clause_no_owner[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        with k = Kn(pool[t]()) { let r = p.peek(); k.e(); *r }
    } }
}
fn main[al: Alloc]() -> Int { arena_field[al]() +% pool_field[al]() +% finally_field[al]() +% clause_no_owner[al]() }

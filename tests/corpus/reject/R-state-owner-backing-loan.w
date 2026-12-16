// corpus.md §5.K.4 R-state-owner-backing-loan ❌ R-HandOut, R-Loan, R-Loan, R-Loan, R-Loan
// A handler's state holds an owner over `t`, whose clauses perform on `p`, while `r` borrows `p`'s state: a clause allocates through the arena field (`alloc_ref(self.o, …)`), through the pool field (`gen_new(self.nodes, …)`) or hands it to a helper that does (`grow(&mut self.nodes)`), and a `finally` allocates through it at the `with`'s end (decision 708). The handler's facts say its clauses (or its `finally`) enter the backing of an owner in the state, and each `with` enters the backings its constructor arguments brought wherever the instance is entered (each perform) or at its exits. Receiver-loan monitor.
//~ ERROR R-HandOut @10
//~ ERROR R-Loan @26
//~ ERROR R-Loan @31
//~ ERROR R-Loan @36
//~ ERROR R-Loan @43
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect E { tail op e() -> Unit; }
handler Ka(o: Arena) for E { tail e() { let q = alloc_ref(self.o, array_repeat(0u8, 8192)); () } finally { let o = self.o; forget o } }
handler Kp(nodes: Pool) for E { tail e() { let g = gen_new(self.nodes, 5); () } finally { let n = self.nodes; destroy n } }
fn grow(q: &mut Pool) -> Unit { let g = gen_new(*q, 5); () }
handler Kh(mut nodes: Pool) for E { tail e() { grow(&mut self.nodes) } finally { let n = self.nodes; destroy n } }
handler Kf(nodes: Pool) for E { tail e() { () } finally { let g = gen_new(self.nodes, 5); let n = self.nodes; destroy n } }
handler Kn(nodes: Pool) for E { tail e() { () } finally { let n = self.nodes; destroy n } }
fn arena_field[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t](); with a { let x = rc[a.alloc](5); destroy x; };
        with k = Ka(a) { let r = p.peek(); k.e(); *r }
    } }
}
fn pool_field[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        with k = Kp(pool[t]()) { let r = p.peek(); k.e(); *r }
    } }
}
fn helper_field[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        with k = Kh(pool[t]()) { let r = p.peek(); k.e(); *r }
    } }
}
fn finally_field[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let q = pool[t]();
        let r = p.peek();
        let v = with k = Kf(q) { k.e(); 1 };
        *r +% v
    } }
}
fn main[al: Alloc]() -> Int { arena_field[al]() +% pool_field[al]() +% helper_field[al]() +% finally_field[al]() }

// corpus.md §5.K.58 A-state-owner-backing-beside-closure ✅ R-Loan: a handler whose clause allocates through the pool its state holds, over `al`, also holds a closure that captures `t`, whose clauses enter `p`, and is entered while `r` borrows `p`'s state
// The backings a state owner brings are those of the constructor arguments whose type is, holds or borrows an owner (`hands_instance`, decision 708): the pool's `al`, not the closure's `t`, which no clause calls. Value 1. (kills `replace Index<'p>::hands_instance -> bool with true`)
//~ OUTCOME value 1
effect Peek { tail op peek() -> &Int; }
handler P(n: Int, mut b: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect E { tail op e() -> Unit; }
handler Kp(nodes: Pool, f: fn() -> Int) for E { tail e() { let g = gen_new(self.nodes, 5); () } finally { let n = self.nodes; destroy n } }
fn main[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        with k = Kp(pool[al](), || -> Int { let q = arena[t](); forget q; 5 }) { let r = p.peek(); k.e(); *r }
    } }
}

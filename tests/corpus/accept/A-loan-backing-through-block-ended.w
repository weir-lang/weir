// corpus.md §5.K.4 A-loan-backing-through-block-ended ✅
// As R-loan-backing-through-block with `p`'s state read before the allocation and `r` dead after it: nothing borrows `p`'s state where `t`'s clauses run (decision 698). Value 1.
//~ OUTCOME value 1
effect Peek { tail op peek() -> &Int; }
handler P(n: Int, mut b: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn main[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let a = { arena[t]() };
        let pr = p.peek();
        let v = *pr;
        with a { let x = rc[a.alloc](5); destroy x; };
        v
    } }
}

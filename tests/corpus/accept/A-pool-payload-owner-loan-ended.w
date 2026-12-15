// corpus.md §5.K.155 A-pool-payload-owner-loan-ended ✅ R-pool-payload-owner-release's neighbour: the borrow `r` of `p`'s state ends before `destroy q` enters `Tr`'s clause
// Decision 2942. The pool's release enters `Tr`'s `free`, which calls `p.peek`; `r` is read into `v` before it, so no borrow of `p`'s state is held across that clause (value 1).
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
        let q = pool[al]();
        let a = arena[t]();
        with a { let b = rc[a.alloc](5); destroy b };
        let n = gen_new(q, Some<Arena>(a));
        let r = p.peek();
        let v = *r;
        destroy q;
        v
    } }
}

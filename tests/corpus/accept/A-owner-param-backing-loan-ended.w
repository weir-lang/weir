// corpus.md §5.K.4 A-owner-param-backing-loan-ended ✅
// As R-owner-param-backing-loan's `pools` with `p`'s state read before the calls: nothing borrows it where `grow` enters `t` (decision 699). Value 1.
//~ OUTCOME value 1
effect Peek { tail op peek() -> &Int; }
handler P(n: Int, mut b: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn grow(q: &mut Pool) -> Unit { let g = gen_new(*q, 5); () }
fn main[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let a = pool[t]();
        let pr = p.peek();
        let v = *pr;
        grow(&mut a);
        destroy a; v
    } }
}

// corpus.md §5.K.4 A-owner-maybe-release-loan-ended ✅
// As R-owner-maybe-release-loan with `p`'s state read before each maybe-owned arena's release and `r` dead after it: nothing borrows `p`'s state where `t`'s clauses run (decision 702). Value 2.
//~ OUTCOME value 2
effect Peek { tail op peek() -> &Int; }
handler P(n: Int, mut b: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn rel(a: Arena) -> Unit { if coin() { forget a } else { () } }
fn inner[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        {
            let a = arena[t]();
            with a { let x = rc[a.alloc](5); destroy x; };
            if coin() { destroy a } else { () };
            let r = p.peek();
            *r
        }
    } }
}
fn param[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        let r = p.peek();
        let v = *r;
        rel(a);
        v
    } }
}
fn main[al: Alloc]() -> Int { inner[al]() +% param[al]() }

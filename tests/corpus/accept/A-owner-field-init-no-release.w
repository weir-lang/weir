// corpus.md §5.K.58 A-owner-field-init-no-release ✅ R-Loan: initialising a struct's second arena field releases no old value, though the first field's arena is backed by `t`, which enters `p`, while `r` borrows `p`'s state
// `h.b = arena[al]()` initialises uninitialised storage (R-Init): there is no old value to release (decision 704), so nothing enters `t` there. Value 1. (kills `replace && with || in Checker<'p>::check_assign`)
//~ OUTCOME value 1
effect Peek { tail op peek() -> &Int; }
handler P(n: Int, mut b: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct Two: forget { a: Arena, b: Arena }
fn main[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let h: Two = uninit;
        h.a = arena[t]();
        let r = p.peek();
        h.b = arena[al]();
        let v = *r;
        forget h;
        v
    } }
}

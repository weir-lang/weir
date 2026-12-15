// corpus.md §5.K.4 R-loan-backing-through-block ❌ R-HandOut, R-Loan, R-Loan
// An owner made by a block (`{ arena[t]() }`) or returned by a call allocates through `t`, whose `alloc` clause performs on `p`, while `r` borrows `p`'s state (decision 698): the owner's backing is the instance its value depends on, so the allocation enters `t` and its Δ_inst. Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @19
//~ ERROR R-Loan @27
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn mk[c: Alloc]() -> Arena { arena[c]() }
fn blk[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = { arena[t]() };
        let r = p.peek();
        with a { let x = rc[a.alloc](5); destroy x; };
        *r
    } }
}
fn call[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = mk[t]();
        let r = p.peek();
        with a { let x = rc[a.alloc](5); destroy x; };
        *r
    } }
}
fn main[al: Alloc]() -> Int { blk[al]() +% call[al]() }

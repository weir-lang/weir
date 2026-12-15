// corpus.md §5.K.4 R-implicit-release-loan-mutex ❌ R-HandOut, R-Loan: R-implicit-release-loan's `Mutex` local alone: assigning over `m` drops the live `Mutex[Arena]` it held, releasing the arena through `t`, whose `free` clause performs on `p` while `r` borrows `p`'s state
// Decision 3990: dropping a live mutex drops its payload as the payload's own drop would (`M::dropped`), so the arena is released there; judged as owed by `owes` instead, an arena owes nothing, nothing was released, and the unchecked run ended `value 1`. Receiver-loan monitor.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @19
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn main[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        let m = mutex(a); let m2 = mutex(arena[al]());
        let r = p.peek();
        m = m2;
        *r
    } }
}

// corpus.md §5.K.155 R-loan-backing-answer-exit ❌ R-HandOut, R-Loan: a `once` clause destroys the `with`'s value, an arena over `Tr`, then throws to an outer `Catch` while `main` borrows `p`'s state
// Decision 2964 (hole). A clause that may destroy an owner-holding `R` enters its backing at the `with`'s exit, which the code around the `with` now meets. Receiver-loan monitor.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @25
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Q { once op a() -> Unit; }
handler Catch for Throw { raise throw(m: Str) { 0 } }
handler Done[e: Throw, al: Alloc] for Q { once a() cont k {
    let r = resume k(());
    destroy r;
    e.throw("x")
} }
fn main[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t](); with a { let b = rc[a.alloc](5); destroy b };
        let q = p.peek();
        let z = with c = Catch {
            let d = with h = Done[c, al] { h.a(); a };
            forget d;
            1
        };
        z +% *q
    } }
}

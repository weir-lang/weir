// corpus.md §5.K.155 A-loan-backing-answer-exit-ended ✅ R-loan-backing-answer-exit's neighbour: the borrow ended before the `with`, or the arena is over the root's `Alloc`
// Decision 2964. `ended` reads `*q` first; `plain`'s arena backing enters no instance (value 2).
//~ OUTCOME value 2
effect Peek { tail op peek() -> &Int; }
handler P(n: Int, mut b: Int) for Peek { tail peek() { &self.n } }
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
fn ended[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let a = arena[t](); with a { let b = rc[a.alloc](5); destroy b };
        let q = p.peek();
        let n = *q;
        let z = with c = Catch {
            let d = with h = Done[c, al] { h.a(); a };
            forget d;
            1
        };
        z +% n
    } }
}
fn plain[al: Alloc]() -> Int {
    with p = P(1, 0) {
        let a = arena[al](); with a { let b = rc[a.alloc](5); destroy b };
        let q = p.peek();
        let z = with c = Catch {
            let d = with h = Done[c, al] { h.a(); a };
            forget d;
            1
        };
        z +% *q
    }
}
fn main[al: Alloc]() -> Int { ended[al]() +% plain[al]() }

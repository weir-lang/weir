// corpus.md §5.K.155 A-loan-backing-answer-drop-ended ✅ R-loan-backing-answer-drop's neighbour: the borrow ended before the `with`, or the arena is over the root's `Alloc`
// Decision 3141. `ended` reads `*q` first; `plain`'s and `fixed`'s arena backings enter no instance. The clause discards its `resume` value, owns it on only one path at the throw, or drops it at the type `Arena` it fixes; each releases the arena without a `destroy` (value 3). `ended`'s release, the statement `resume k(());`, hands the chunk back through `t`'s `free`, which traces it.
//~ OUTCOME value 3
//~ TRACE free
effect Peek { tail op peek() -> &Int; }
handler P(n: Int, mut b: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); event("free"); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Q { once op a() -> Unit; }
handler Catch for Throw { raise throw(m: Str) { 0 } }
handler Discard[e: Throw, al: Alloc] for Q { once a() cont k {
    resume k(());
    e.throw("x")
} }
handler Partly[e: Throw, al: Alloc] for Q { once a() cont k {
    let r = resume k(());
    if coin() { forget r; } else { () };
    e.throw("x")
} }
handler Fixes[al: Alloc] for Q { once a() cont k {
    let r = resume k(());
    arena[al]()
} }
fn ended[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let a = arena[t](); with a { let b = rc[a.alloc](5); destroy b };
        let q = p.peek();
        let n = *q;
        let z = with c = Catch {
            let d = with h = Discard[c, al] { h.a(); a };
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
            let d = with h = Partly[c, al] { h.a(); a };
            forget d;
            1
        };
        z +% *q
    }
}
fn fixed[al: Alloc]() -> Int {
    with p = P(1, 0) {
        let a = arena[al](); with a { let b = rc[a.alloc](5); destroy b };
        let q = p.peek();
        let d = with h = Fixes[al] { h.a(); a };
        forget d;
        *q
    }
}
fn main[al: Alloc]() -> Int { ended[al]() +% plain[al]() +% fixed[al]() }

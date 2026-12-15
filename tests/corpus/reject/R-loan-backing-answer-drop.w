// corpus.md §5.K.155 R-loan-backing-answer-drop ❌ R-HandOut, R-Loan: a `once` clause releases the `with`'s value, an arena over `Tr`, without `destroy` (a discarded `resume` value, one owned on only some paths at a throw, or one at the type `Arena` the clause fixes) while the code around the `with` borrows `p`'s state
// Decision 3141 (hole). A clause releases the body's value without a `destroy` under a `forget` answer bound (where it discards it, where a scope or an abort ends it), and in any way at an answer type a clause fixes. That release enters its backing as decision 2964's `destroy` does, at the `with`'s exit, which the code around the `with` now meets. Receiver-loan monitor.
//~ ERROR R-HandOut @9
//~ ERROR R-Loan @35
//~ ERROR R-Loan @47
//~ ERROR R-Loan @58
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
fn discarded[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t](); with a { let b = rc[a.alloc](5); destroy b };
        let q = p.peek();
        let z = with c = Catch {
            let d = with h = Discard[c, al] { h.a(); a };
            forget d;
            1
        };
        z +% *q
    } }
}
fn some_paths[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t](); with a { let b = rc[a.alloc](5); destroy b };
        let q = p.peek();
        let z = with c = Catch {
            let d = with h = Partly[c, al] { h.a(); a };
            forget d;
            1
        };
        z +% *q
    } }
}
fn fixed[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t](); with a { let b = rc[a.alloc](5); destroy b };
        let q = p.peek();
        let d = with h = Fixes[al] { h.a(); a };
        forget d;
        *q
    } }
}
fn main[al: Alloc]() -> Int { discarded[al]() +% some_paths[al]() +% fixed[al]() }

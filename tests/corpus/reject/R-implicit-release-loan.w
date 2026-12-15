// corpus.md §5.K.4 R-implicit-release-loan ❌ R-HandOut, R-Loan, R-Loan, R-Loan, R-Loan, R-Loan, R-Loan, R-Loan, R-Loan, R-Loan, R-Loan, R-Loan
// Every point where code drops an arena over `t`, whose `free` clause performs on `p`, releases it through `t` while `r` borrows `p`'s state (decision 704): a statement's value (a block, a call's result), the old value of an assignment (a `Mutex` local, an owner field), the rest of a projected temporary, a payload a `_` drops, the handler state a `with` drops at its end (no `finally`, one that consumes the field on only some paths, one that destroys it), and a pending operand an abort or a `break` abandons. Each goes through the one implicit release, which enters `t` and its Δ_inst. Receiver-loan monitor.
//~ ERROR R-HandOut @17
//~ ERROR R-Loan @39
//~ ERROR R-Loan @49
//~ ERROR R-Loan @59
//~ ERROR R-Loan @69
//~ ERROR R-Loan @79
//~ ERROR R-Loan @89
//~ ERROR R-Loan @99
//~ ERROR R-Loan @109
//~ ERROR R-Loan @119
//~ ERROR R-Loan @129
//~ ERROR R-Loan @139
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Ex { raise op boom() -> !; }
handler Catch for Ex shared { raise boom() { 7 } }
effect E { tail op e() -> Unit; }
handler K(o: Arena) for E { tail e() { () } }
handler Kf(o: Arena) for E { tail e() { () } finally { if coin() { let o = self.o; forget o } else { () } } }
handler Kd(o: Arena) for E { tail e() { () } finally { let o = self.o; destroy o } }
struct Hold: forget { o: Arena, n: Int }
fn mkh(o: Arena) -> Hold { Hold { o: o, n: 1 } }
fn idt(a: Arena) -> Arena { a }
fn take2(a: Arena, n: Int) -> Int { forget a; n }
fn at_stmt[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        
        let r = p.peek();
        { a };
        *r
    } }
}
fn at_call[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        
        let r = p.peek();
        idt(a);
        *r
    } }
}
fn at_local[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        let m = mutex(a); let m2 = mutex(arena[al]());
        let r = p.peek();
        m = m2;
        *r
    } }
}
fn at_field[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        let h = mkh(a); let a2 = arena[al]();
        let r = p.peek();
        h.o = a2;
        *r
    } }
}
fn at_project[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        
        let r = p.peek();
        let n = mkh(a).n;
        *r
    } }
}
fn at_wild[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        let o = Some<Arena>(a);
        let r = p.peek();
        let n = match o { Some(_) => 1, None => 0 };
        *r
    } }
}
fn at_state[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        
        let r = p.peek();
        with k = K(a) { k.e() };
        *r
    } }
}
fn at_finally[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        
        let r = p.peek();
        with k = Kf(a) { k.e() };
        *r
    } }
}
fn at_destroyed[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        
        let r = p.peek();
        with k = Kd(a) { k.e() };
        *r
    } }
}
fn at_abort[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        
        let r = p.peek();
        let n = with c = Catch { take2(a, c.boom()) };
        *r
    } }
}
fn at_exit[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        
        let r = p.peek();
        let n = loop { break take2(a, { break 3 }) };
        *r
    } }
}
fn main[al: Alloc]() -> Int { at_stmt[al]() +% at_call[al]() +% at_local[al]() +% at_field[al]() +% at_project[al]() +% at_wild[al]() +% at_state[al]() +% at_finally[al]() +% at_destroyed[al]() +% at_abort[al]() +% at_exit[al]() }

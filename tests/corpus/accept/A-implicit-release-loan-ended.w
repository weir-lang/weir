// corpus.md §5.K.4 A-implicit-release-loan-ended ✅
// As R-implicit-release-loan with `p`'s state read before each release and `r` dead after it: nothing borrows `p`'s state where `t`'s clauses run (decision 704). Each release hands the arena's chunk back through `t`'s `free`, which traces it: 11 on the default path, where `Kf`'s `finally` leaves its state to the `with`. Value 11.
//~ OUTCOME value 11
//~ TRACE free, free, free, free, free, free, free, free, free, free, free
effect Peek { tail op peek() -> &Int; }
handler P(n: Int, mut b: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); event("free"); up.free(m) }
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
    with p = P(1, 0) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        
        let v = { let r = p.peek(); *r };
        { a };
        v
    } }
}
fn at_call[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        
        let v = { let r = p.peek(); *r };
        idt(a);
        v
    } }
}
fn at_local[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        let m = mutex(a); let m2 = mutex(arena[al]());
        let v = { let r = p.peek(); *r };
        m = m2;
        v
    } }
}
fn at_field[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        let h = mkh(a); let a2 = arena[al]();
        let v = { let r = p.peek(); *r };
        h.o = a2;
        v
    } }
}
fn at_project[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        
        let v = { let r = p.peek(); *r };
        let n = mkh(a).n;
        v
    } }
}
fn at_wild[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        let o = Some<Arena>(a);
        let v = { let r = p.peek(); *r };
        let n = match o { Some(_) => 1, None => 0 };
        v
    } }
}
fn at_state[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        
        let v = { let r = p.peek(); *r };
        with k = K(a) { k.e() };
        v
    } }
}
fn at_finally[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        
        let v = { let r = p.peek(); *r };
        with k = Kf(a) { k.e() };
        v
    } }
}
fn at_destroyed[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        
        let v = { let r = p.peek(); *r };
        with k = Kd(a) { k.e() };
        v
    } }
}
fn at_abort[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        
        let v = { let r = p.peek(); *r };
        let n = with c = Catch { take2(a, c.boom()) };
        v
    } }
}
fn at_exit[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        
        let v = { let r = p.peek(); *r };
        let n = loop { break take2(a, { break 3 }) };
        v
    } }
}
fn main[al: Alloc]() -> Int { at_stmt[al]() +% at_call[al]() +% at_local[al]() +% at_field[al]() +% at_project[al]() +% at_wild[al]() +% at_state[al]() +% at_finally[al]() +% at_destroyed[al]() +% at_abort[al]() +% at_exit[al]() }

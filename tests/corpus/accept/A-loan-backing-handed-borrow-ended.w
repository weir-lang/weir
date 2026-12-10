// corpus.md §5.K.155 A-loan-backing-handed-borrow-ended ✅ R-loan-backing-handed-borrow's neighbour: the borrow handed is shared, or of a copy read before the call, or the arena is over the root's `Alloc`
// Decision 3251. A shared borrow of the `shared` `p` meets the backing's `p.peek()` in a mode they share, a borrow of a local meets no backing, and an arena over `al` enters no instance (value 6). `P` lends `self.k`, a field it does not declare `mut`, which no clause writes, so the borrow handed is frozen as the mode rule takes it to be: it lent its `mut` `n` (`peek() { &self.n }`, `pm() { &mut self.n }`), a cell no `shared` clause borrows since R-SharedState clause 8 (decisions 8061, 8062), and the copy and the `with` constructor now start from `p.peek()`. The original with `peek` writing `self.n` before lending it is R-shared-state-cell-borrow (decision 8060's mutant).
//~ OUTCOME value 6
effect Pk { tail op peek() -> &Int; }
handler P(k: Int) for Pk shared { tail peek() { &self.k } }
handler Tr[up: Alloc, p: Pk] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn get(q: &Int, x: Arena) -> Int { destroy x; *q }
fn set(q: &mut Int, x: Arena) -> Int { destroy x; *q = 1; 1 }
fn read[p: Pk](x: Arena) -> Int { get(p.peek(), x) }
fn copied[p: Pk](x: Arena) -> Int { let r = p.peek(); let m = *r; let c = m; set(&mut c, x) }
effect Go { tail op go() -> Int; }
handler Hold(q: &Int, a: Arena) for Go { tail go() { *self.q } finally { let a = self.a; destroy a; let v = *self.q; () } }
fn ctor[p: Pk](x: Arena) -> Int { with h = Hold(p.peek(), x) { h.go() } }
fn main[al: Alloc]() -> Int {
    let n1 = with p = P(1) { with t = Tr[al, p] {
        let a = arena[t](); with a { let b = rc[a.alloc](5); destroy b };
        read[p](a)
    } };
    let n2 = with p = P(2) { with t = Tr[al, p] {
        let a = arena[t](); with a { let b = rc[a.alloc](5); destroy b };
        copied[p](a)
    } };
    let n3 = with p = P(4) {
        let a = arena[al](); with a { let b = rc[a.alloc](5); destroy b };
        ctor[p](a)
    };
    n1 +% n2 +% n3
}

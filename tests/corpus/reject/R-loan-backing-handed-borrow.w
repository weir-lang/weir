// corpus.md §5.K.155 R-loan-backing-handed-borrow ❌ R-HandOut, R-Loan, R-SharedState: code hands an `&mut` borrow of the `shared` `p`'s state, together with an arena it was handed, to code that destroys the arena while it holds the borrow: a function's call, a clause's call, a callback's call, and a `with` whose `finally` destroys its arena field, the arena over `Tr[al, p]`, whose clauses read `p`
// Decision 3251 (hole, found while tracing decision 3250). The check of a unit's unseen backings met the borrows live around the use, never the arguments the use hands with the owner, which the code running the backing holds there; a backing in view met them already (`entry_check`). Receiver-loan monitor.
//~ ERROR R-HandOut @11
//~ ERROR R-SharedState @11
//~ ERROR R-Loan @20
//~ ERROR R-Loan @28
//~ ERROR R-Loan @32
//~ ERROR R-Loan @34
//~ UNCHECKED violation receiver-loan
effect Pk { tail op peek() -> &Int; tail op pm() -> &mut Int; }
handler P(mut n: Int) for Pk shared { tail peek() { &self.n } tail pm() { &mut self.n } }
handler Tr[up: Alloc, p: Pk] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn set(q: &mut Int, x: Arena) -> Int { destroy x; *q = 1; 1 }
fn call[p: Pk](x: Arena) -> Int { set(p.pm(), x) }
effect Use { tail op u(x: Arena) -> Int; }
handler K[p: Pk] for Use shared { tail u(x: Arena) { set(p.pm(), x) } }
fn cb[p: Pk](x: Arena, g: fn(&mut Int, Arena) -> Int) -> Int { g(p.pm(), x) }
effect Go { tail op go() -> Int; }
handler Hold(q: &mut Int, a: Arena) for Go { tail go() { *self.q } finally { let a = self.a; destroy a; let v = *self.q; () } }
fn ctor[p: Pk](x: Arena) -> Int { with h = Hold(p.pm(), x) { h.go() } }
fn main[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t](); with a { let b = rc[a.alloc](5); destroy b };
        let n1 = call[p](a);
        let b = arena[t](); with b { let c = rc[b.alloc](5); destroy c };
        let n2 = with k = K[p] { k.u(b) };
        let c = arena[t](); with c { let d = rc[c.alloc](5); destroy d };
        let n3 = cb[p](c, |q: &mut Int, y: Arena| -> Int { destroy y; *q });
        let d = arena[t](); with d { let e = rc[d.alloc](5); destroy e };
        let n4 = ctor[p](d);
        n1 +% n2 +% n3 +% n4
    } }
}

// corpus.md §5.K.61 A-owner-backing-routes-loan-ended ✅ R-Loan: as R-owner-backing-state-param and R-owner-backing-callback with `p`'s state read before each call: nothing borrows it where `t` is entered (value 4)
// Each call runs `t`'s clauses in code that does not see `t`: `g`'s `with`, `apply`'s callback, the `with_lock` callback. The control-conformance oracle holds each run of `t` to a backing entry at the call in the function that made the owner (decision 722).
//~ OUTCOME value 4
effect Peek { tail op peek() -> &Int; }
handler P(n: Int, mut b: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect E { tail op e() -> Unit; }
struct Entry: forget copy { hits: Int }
handler K(nodes: Pool) for E {
    tail e() { let g = gen_new(self.nodes, 5); () }
    finally { let n = self.nodes; destroy n }
}
fn g(q: Pool) -> Unit { with k = K(q) { k.e() } }
fn apply(a: Arena, f: fn(Arena) -> Int) -> Int { f(a) }
fn state_param[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] { let q = pool[t](); let v = { let r = p.peek(); *r }; g(q); v } }
}
fn handed[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let a = arena[t]();
        let v = { let r = p.peek(); *r };
        v +% apply(a, |b: Arena| -> Int { with b { let x = rc[b.alloc](5); destroy x; }; 0 })
    } }
}
fn locked[al: Alloc, pn: Panic, l: Lock]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let m = mutex(pool[t]());
        let v = { let r = p.peek(); *r };
        let n = l.with_lock(&m, |q: &mut Pool| -> Int { let g = gen_new(*q, Entry { hits: 0 }); (*[pn] g).hits });
        destroy m;
        v +% n
    } }
}
fn main[al: Alloc, pn: Panic, l: Lock]() -> Int { state_param[al]() +% handed[al]() +% locked[al, pn, l]() +% 1 }

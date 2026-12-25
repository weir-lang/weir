// corpus.md §5.K.155 A-noreentry-state-backing-other ✅ R-NoReentry, R-Loan: R-noreentry-state-backing's neighbour whose arenas' backing performs on another instance (decision 16512)
//~ OUTCOME value 35
effect P { tail op p(f: fn() -> Int) -> Int; tail op q() -> Int; }
handler HP(mut n: Int) for P { tail p(f: fn() -> Int) { let r = &mut self.n; let v = f(); *r = *r +% 1; v +% *r } tail q() { self.n = self.n +% 10; self.n } }
handler Tr[up: Alloc, k: P] for Alloc region up {
    tail alloc(l: Layout) { let r = k.q(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = k.q(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct V: forget copy { x: Int }
effect G { tail op g() -> Int; }
handler Own(r: Arena) for G { tail g() { let v = alloc_ref(self.r, V { x: 1 }); v.x } finally { let r = self.r; destroy r } }
handler Use[al: Alloc] for G { tail g() { let b = rc[al](5); destroy b; 1 } }
fn k[c: P, g: G]() -> Int { c.p(|| -> Int { g.g() }) }
fn direct[c: P, t: Alloc]() -> Int { with z = Own(arena[t]()) { c.p(|| -> Int { z.g() }) } }
fn called[c: P, t: Alloc]() -> Int { with z = Own(arena[t]()) { k[c, z]() } }
fn handed[c: P](r: Arena) -> Int { with z = Own(r) { k[c, z]() } }
fn region[c: P, t: Alloc]() -> Int { let r = arena[t](); let n = with r { with z = Use[r.alloc] { k[c, z]() } }; destroy r; n }
fn regioned[c: P](r: Arena) -> Int { let n = with r { with z = Use[r.alloc] { k[c, z]() } }; destroy r; n }
fn main[al: Alloc]() -> Int { with a = HP(0) { with b = HP(0) { with t = Tr[al, b] {
    let v0 = with z = Own(arena[t]()) { a.p(|| -> Int { z.g() }) };
    let v1 = with z = Own(arena[t]()) { k[a, z]() };
    let v2 = direct[a, t]();
    let v3 = called[a, t]();
    let v4 = handed[a](arena[t]());
    let v5 = region[a, t]();
    v0 +% v1 +% v2 +% v3 +% v4 +% v5 +% regioned[a](arena[t]())
} } } }

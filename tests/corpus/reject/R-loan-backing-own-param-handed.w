// corpus.md §5.K.155 R-loan-backing-own-param-handed ❌ R-Loan clause 13: a closure holding a loan of its own capability parameter where the backing of an arena it is handed runs is handed on, and its holder supplies an arena over that instance (decision 16513)
// Its holder sees neither, so it is only called by name, as a closure whose loans involve two of its capability parameters is (decision 735).
//~ ERROR R-Loan @17
//~ UNCHECKED violation receiver-loan
effect P { tail op p(f: fn() -> Int) -> Int; tail op pk() -> &Int; tail op q() -> Int; }
handler HP(m: Int, mut n: Int) for P { tail p(f: fn() -> Int) { let r = &mut self.n; let v = f(); *r = *r +% 1; v +% *r } tail pk() { &self.m } tail q() { self.n = self.n +% 10; self.n } }
handler Tr[up: Alloc, k: P] for Alloc region up {
    tail alloc(l: Layout) { let r = k.q(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = k.q(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct V: forget copy { x: Int }
fn put(r: &Arena) -> Int { let v = alloc_ref(r, V { x: 1 }); v.x }
fn under[c: P](r: &Arena) -> Int { c.p(|| -> Int { put(r) }) }
fn hold[c: P, t: Alloc](j: fn[d: P any](&Arena) -> Int) -> Int { let r = arena[t](); let n = j[c](&r); destroy r; n }
fn main[al: Alloc]() -> Int { with a = HP(0, 0) { with t = Tr[al, a] {
    hold[a, t](fn[d: P any] |r: &Arena| -> Int { under[d](r) })
} } }

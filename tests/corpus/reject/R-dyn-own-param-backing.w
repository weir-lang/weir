// corpus.md §5.K.155 R-dyn-own-param-backing ❌ R-Dyn: a boxed closure holds a loan of its capability parameter where the backing of an arena it is handed runs, and a call supplies an arena over that instance (decision 16513)
// The box's type does not show the loan (R-Loan clause 13).
//~ ERROR R-Dyn @16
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
fn main[al: Alloc, fr: Free]() -> Int { with a = HP(0, 0) { with t = Tr[al, a] {
    let g = dyn[al] fn[d: P any, x: Alloc] |r: &Arena| -> Int { let b = rc[x](1); destroy b; under[d](r) };
    let r = arena[t]();
    let v = g[a, al](&r) on_abort { destroy r; destroy[fr] g };
    destroy r; destroy[fr] g;
    v
} } }

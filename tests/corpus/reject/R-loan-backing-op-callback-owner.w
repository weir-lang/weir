// corpus.md §5.K.155 R-loan-backing-op-callback-owner ❌ R-Loan clause 13: a generic function hands its callback to an op of `m`, whose handler calls it on an arena of its own over an allocator that performs on the `a` the closure holds a borrow of (decision 16513)
// The function makes no `T`, and `mc` returns none: it lends one to the callback it is handed.
//~ ERROR R-Loan @19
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
fn makes[t: Alloc](j: fn(&Arena) -> Int) -> Int { let r = arena[t](); let n = j(&r); destroy r; n }
effect Mc<S: destruct> { tail op mc(j: fn(&S) -> Int) -> Int; }
handler HMc[t: Alloc] for Mc<Arena> { tail mc(j: fn(&Arena) -> Int) { makes[t](j) } }
fn h<T: destruct>[m: Mc<T>](j: fn(&T) -> Int) -> Int { m.mc(j) }
fn main[al: Alloc]() -> Int { with a = HP(0, 0) { with t = Tr[al, a] { with m = HMc[t] {
    h<Arena>[m](|x: &Arena| -> Int { let b = a.pk(); put(x) +% *b })
} } } }

// corpus.md §5.K.155 R-loan-backing-params-pair ❌ R-Loan clauses 12 and 13: a function's callee holds a loan of its parameter `c` where the backing of an arena runs, one the function makes over its parameter `t` or takes from an op of its parameter `m`, and `main` supplies a `t` or an `m` whose clauses perform on `c`'s instance (decision 16514)
// The function records the loan of `c` where `t` or `m` runs, which only its caller can judge.
//~ ERROR R-Loan @26
//~ ERROR R-Loan @27
//~ ERROR R-Loan @28
//~ ERROR R-Loan @29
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
fn beside[c: P](r: Arena) -> Int { let b = c.pk(); let n = put(&r) +% *b; destroy r; n }
effect Mk { tail op mk() -> Arena; }
handler HMk[t: Alloc] for Mk { tail mk() { arena[t]() } }
fn made[c: P, t: Alloc]() -> Int { let r = arena[t](); let n = under[c](&r); destroy r; n }
fn given[c: P, t: Alloc]() -> Int { beside[c](arena[t]()) }
fn lent[c: P, m: Mk]() -> Int { let r = m.mk(); let n = under[c](&r); destroy r; n }
fn lent_by[m: Mk](j: fn(&Arena) -> Int) -> Int { let r = m.mk(); let n = j(&r); destroy r; n }
fn main[al: Alloc]() -> Int { with a = HP(0, 0) { with t = Tr[al, a] { with m = HMk[t] {
    let v1 = made[a, t]();
    let v2 = given[a, t]();
    let v3 = lent[a, m]();
    v1 +% v2 +% v3 +% lent_by[m](|r: &Arena| -> Int { under[a](r) })
} } } }

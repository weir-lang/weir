// corpus.md §5.K.155 R-loan-backing-perform-param ❌ R-Loan clauses 12 and 13: code hands an op of its parameter `s` an arena over its parameter `t`, and `main` supplies an `s` whose clause runs the arena's backing under the receiver of the `a` it was given, and a `t` that performs on `a` (decision 16514)
// The clause leaves its op argument's owner to the perform, which knows no handler here and records the hold of `s`, and of all `s` was given, across a backing over `t`. In `made` the loan is `c`'s receiver's alone: no op of `P` lends a borrow.
//~ ERROR R-Loan @29
//~ ERROR R-Loan @30
//~ ERROR R-Loan @31
//~ ERROR R-Loan @32
//~ ERROR R-Loan @33
//~ UNCHECKED violation receiver-loan
effect P { tail op p(f: fn() -> Int) -> Int; tail op q() -> Int; }
handler HP(mut n: Int) for P { tail p(f: fn() -> Int) { let r = &mut self.n; let v = f(); *r = *r +% 1; v +% *r } tail q() { self.n = self.n +% 10; self.n } }
handler Tr[up: Alloc, k: P] for Alloc region up {
    tail alloc(l: Layout) { let r = k.q(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = k.q(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct V: forget copy { x: Int }
fn put(r: &Arena) -> Int { let v = alloc_ref(r, V { x: 1 }); v.x }
fn under[c: P](r: &Arena) -> Int { c.p(|| -> Int { put(r) }) }
fn made[c: P, t: Alloc]() -> Int { let r = arena[t](); let n = under[c](&r); destroy r; n }
fn brings(r: Arena, j: fn(&Arena) -> Int) -> Int { let n = j(&r); destroy r; n }
effect Q { tail op qq(r: Arena) -> Int; }
handler Uses[k: P] for Q { tail qq(r: Arena) { brings(r, |x: &Arena| -> Int { under[k](x) }) } }
handler Fwd[s: Q] for Q { tail qq(r: Arena) { s.qq(r) } }
fn via[s: Q, t: Alloc]() -> Int { s.qq(arena[t]()) }
fn outer[s: Q, t: Alloc]() -> Int { via[s, t]() }
effect W { tail op w() -> Int; }
handler Via[s: Q, t: Alloc] for W { tail w() { s.qq(arena[t]()) } }
fn main[al: Alloc]() -> Int { with a = HP(0) { with t = Tr[al, a] { with s = Uses[a] { with f = Fwd[s] {
    let v0 = made[a, t]();
    let v1 = via[s, t]();
    let v2 = outer[s, t]();
    let v3 = via[f, t]();
    let v4 = with w = Via[s, t] { w.w() };
    v0 +% v1 +% v2 +% v3 +% v4
} } } } }

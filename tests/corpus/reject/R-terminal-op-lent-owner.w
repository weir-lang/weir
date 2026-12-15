// corpus.md §5.O.6 R-terminal-op-lent-owner ❌ R-HandOut, R-Conform, R-Bound, R-Loan: a `terminal` clause allocates through the arena its Δ_inst capability's op lends out of that instance's state, an arena over a backing whose `alloc` loops (decision 10330)
// `Fail` was handed `g`, so the arena `g.get()` lends is out of its view (R-BoundSupply clause 4): the clause cannot be shown to terminate (R-Conform), and that unseen backing may enter `g` while the argument borrows its state (R-Loan). The perform requires `g: terminates` of the capability `main` supplies, whose clause row carries the lent field's backing with `Spin`'s `diverge` (R-BoundSupply clause 2), so the supply is R-Bound. Unchecked, the run loops in the backing (fuel).
//~ ERROR R-HandOut @12
//~ ERROR R-Conform @14
//~ ERROR R-Loan @14
//~ ERROR R-Bound @15
//~ UNCHECKED inconclusive fuel
struct S: forget { v: Int }
handler Spin[up: Alloc] for Alloc region up { tail alloc(l: Layout) { loop {} } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
fn grow(m: &mut Arena) -> Unit { let q = alloc_ref(*m, S { v: 1 }); () }
effect Gb { tail op get() -> &mut Arena[_]; }
handler HB(mut a: Arena) for Gb { tail get() { &mut self.a } finally { let x = self.a; destroy x } }
effect Die { terminal op die() -> !; }
handler Fail[pr: Process, g: Gb] for Die { terminal die() { grow(g.get()); pr.abort() } }
fn main[pr: Process, al: Alloc]() -> Int { with s = Spin[al] { let a = arena[s](); with g = HB(a) { with f = Fail[pr, g] { f.die() } } }; 1 }

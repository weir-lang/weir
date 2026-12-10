// corpus.md §5.K.17 R-bound-shared-exclusive-handler ❌ R-Bound

// An exclusive `Wrap[t]` is non-portable by itself (`Fixed`): R-Bound stays at `h[s]` and `t` is not narrowed. (decision 126 mutation pass; kills `sig_why`'s receiver `||` → `&&` and `==` → `!=`)
//~ ERROR R-Bound @9
effect Q { tail op go() -> Unit; }
handler Wrap for Q { tail go() { event("go") } }
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
pub fn h[c: Q shared]() -> Unit { c.go() }
fn f() -> Unit { with s = Wrap { h[s]() } }
fn main() -> Unit { with c = Catch { f() } }

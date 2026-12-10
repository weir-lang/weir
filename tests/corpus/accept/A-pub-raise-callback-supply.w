// corpus.md §5.P.3 A-pub-raise-callback-supply ✅ a callback's `t: Throw<Int> portable`, which by its bound may migrate and dispatch cross-thread, is supplied to `pub fn half[t: Throw<Int>]`, whose `pub` default is `any local`

// Value 107. `throw` is `raise`, so it takes no S edge; its argument, an `Int`, lends nothing, so no clause holds or pins what its performer lent; and no op hands the handler a task, so its dispatch places nothing. R-Bound asks nothing of components no body can observe through the bound (decision 5156): before, the callback's capability missed `any` and `local`, and surface `catch(|| half(7))` needed `half` to declare `Throw<Int> migrates cross`.
//~ OUTCOME value 107
handler Catch for Throw<Int> shared { raise throw(e: Int) { e +% 100 } }
pub fn half[t: Throw<Int>](x: Int) -> Int { if x == 7 { t.throw(x) } else { x } }
fn run(f: fn[t: Throw<Int> portable]() -> Int) -> Int { with h = Catch { f[h]() } }
fn main() -> Int { run(fn[t: Throw<Int> portable] || -> Int { half[t](7) }) }

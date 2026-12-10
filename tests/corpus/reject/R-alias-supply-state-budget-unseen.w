// corpus.md §5.J R-alias-supply-state-budget-unseen ❌ R-BoundSupply: an unlimited function installs a handler over a capability it was handed, whose clause performs through it, and supplies the instance to a function within `{ Rc2, Alloc }`
// The handed capability's clauses are out of view in `f`, so the instance's clause row takes its atom `Wt` and a stand-in for what its clauses run, `{names any, Wt}`, outside `soft` (R-BoundSupply clauses 3, 4). Unchecked, `effect-row` fires at the `Wt` op inside `g`.
//~ ERROR R-BoundSupply @12
//~ UNCHECKED violation effect-row
limit soft = names only {Rc2, Alloc} ground {};
effect Rc2 { tail op go() -> Unit; }
effect Wt { tail op wait() -> Unit; }
extern "C" fn sleep_ms(a: Int) -> Int with { block } { a }
handler S for Wt shared { tail wait() { sleep_ms(1); () } }
handler K[w: Wt] for Rc2 shared { tail go() { w.wait() } }
fn g[k: Rc2]() -> Unit within soft { k.go() }
fn f[w: Wt]() -> Unit { with k = K[w] { g[k]() } }
fn main() -> Unit {
    with s = S { f[s]() }
}

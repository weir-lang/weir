// corpus.md §5.K.62 A-guard-clause-escape-through-callee ✅ R-OnAbort: a callee given `h` performs `decode`, whose `fallible` clause raises through the `Throw` its handler was given: the guard around the `with` runs for an abort at the call
// `dec[h]()` may abort through `h` by `decode` (its summary's `aborts`), and `Dec`'s clause, which runs on its perform site, escapes through `t` from there (`CapInfo::escapes`, R-Conform clause 3): the call takes that A edge, so the guard is checked where the abort leaves the `with` body. The control-conformance oracle reads the run at the call: the clause ran inside `dec` (decision 724). Trace `guard, caught`.
//~ OUTCOME value 0
//~ TRACE guard, caught
effect D { fallible op decode() -> Int; }
handler Dec[t: Throw] for D { fallible decode() { t.throw("x"); 1 } }
handler Catch for Throw { raise throw(m: Str) { event("caught"); 0 } }
fn dec[h: D]() -> Int { h.decode() }
fn main() -> Int {
    with t = Catch { { with h = Dec[t] { let n = 2; dec[h]() +% n } } on_abort { event("guard") } }
}

// corpus.md §5.K.17 A-bound-quiet-through-handler ✅ `Wrap[m]` reaches a scheduling point only through `m`

// `f` narrows `m` to `quiet` for `h`'s `quiet` bound, which `HQ` satisfies. Outcome value (). (decision 126 mutation pass; kills `CapInfo::cause`'s `quiet` arm, `Eff::sched_why` → empty)
//~ OUTCOME value ()
//~ TRACE go
effect Q { tail op go() -> Unit; }
handler HQ for Q { tail go() { event("go") } }
handler Wrap[m: Q] for Q { tail go() { m.go() } }
pub fn h[c: Q quiet]() -> Unit { c.go() }
fn f[m: Q]() -> Unit { with s = Wrap[m] { h[s]() } }
fn main() -> Unit { with m = HQ { f[m]() } }

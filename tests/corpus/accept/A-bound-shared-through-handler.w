// corpus.md §5.K.17 A-bound-shared-through-handler ✅ A `shared` `Wrap[t]` is non-portable only through `t`

// `f` narrows `t` to `shared`, which the root satisfies. Outcome value (). (decision 126 mutation pass; kills `CapInfo::cause`'s `shared` arm; `sig_why`'s receiver `==` → `!=` and both `delete !`)
//~ OUTCOME value ()
//~ TRACE go
effect Q { tail op go() -> Unit; }
struct U: destruct { x: Int }
handler Wrap[t: Throw] for Q shared { tail go() { event("go"); let u = U { x: 1 }; destroy[t] u } }
pub fn h[c: Q shared]() -> Unit { c.go() }
fn f[t: Throw]() -> Unit { with s = Wrap[t] { h[s]() } }
fn main[t: Throw]() -> Unit { f[t]() }

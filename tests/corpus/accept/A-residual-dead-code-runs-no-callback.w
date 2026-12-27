// corpus.md §5.K.208 A-residual-dead-code-runs-no-callback ✅ R-Residual clause 3: a callback called only after an abort inside a `within q` block runs nowhere, so its edges narrow to nothing and the closure supplied may throw (value 0)
// The call narrowed them, and `main`'s closure was R-Envelope (decision 16692).
//~ OUTCOME value 0
limit q = names any edges {};
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn h(f: fn() -> Int) -> Int { within q { with u = Catch { u.throw("in"); f() } } }
fn main() -> Int { with t = Catch { h(|| -> Int { t.throw("m"); 1 }) } }

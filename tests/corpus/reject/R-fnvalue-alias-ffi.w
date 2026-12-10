// corpus.md §5.K.7 R-fnvalue-alias-ffi ❌ R-Envelope

// `let h = g` aliases a callback, so the C callback's call of `h` escapes `g`'s envelope (foreign-unwind monitor). `h` names `g`'s code (decision 751), so the call in the C callback limits `g`'s envelope to `{}` and `main`'s throwing closure is outside it.
//~ ERROR R-Envelope @9
//~ UNCHECKED violation foreign-unwind
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
extern "C" fn call_it(n: Int, cb: fn(Int, Int) -> Int) -> Int { cb(n, 1) }
fn helper(g: fn() -> Unit) -> Int { let h = g; call_it(1, |a: Int, b: Int| -> Int { h(); a }) }
fn main() -> Unit { with t = Catch { helper(|| -> Unit { t.throw("x") }); () } }
//| fn helper(g: fn() -> Unit) -> Int { let h = g; call_it(1, |a: Int, b: Int| -> Int { h(); a }) }

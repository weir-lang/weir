// corpus.md §5.K.6 R-ffi-c-callback-abort ❌ R-Envelope

// A closure calling `g` inside a plain `"C"` frame limits `g` by `{D}` (foreign-unwind monitor). The closure calls `g` inside a plain `"C"` frame, so `g`'s envelope excludes A.
//~ ERROR R-Envelope @9
//~ UNCHECKED violation foreign-unwind
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
extern "C" fn call_it(n: Int, cb: fn(Int, Int) -> Int) -> Int { cb(n, 1) }
fn helper(g: fn() -> Unit) -> Int { call_it(1, |a: Int, b: Int| -> Int { g(); a }) }
fn main() -> Unit { with t = Catch { helper(|| -> Unit { t.throw("x") }); () } }
//| fn helper(g: fn() -> Unit) -> Int { call_it(1, |a: Int, b: Int| -> Int { g(); a }) }

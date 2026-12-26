// corpus.md §5.K.207 R-fn-value-out-of-a-loop ❌ W-FnValue: `let h = loop { break g }` names no one code, `g` being a callback parameter, so `h` is neither bound nor called
// Found by rewriting the corpus: the self-hosted check took a loop's value for a closure literal's.
//~ ERROR W-FnValue @6
//~ UNCHECKED violation foreign-unwind
extern "C" fn call_it(n: Int, cb: fn(Int, Int) -> Int) -> Int { cb(n, 1) }
fn helper(g: fn() -> Unit) -> Int { let h = loop { break g }; call_it(1, |a: Int, b: Int| -> Int { h(); a }) }
fn main() -> Unit { with t = Catch { helper(|| -> Unit { t.throw("x") }); () } }
handler Catch for Throw { raise throw(m: Str) { event("caught") } }

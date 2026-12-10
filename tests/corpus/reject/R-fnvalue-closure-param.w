// corpus.md §5.K.7 R-fnvalue-closure-param ❌ W-FnValue

// A closure parameter `f: fn() -> Unit` is a callback with no envelope (foreign-unwind monitor). A closure parameter of `fn` type is a callback nothing instantiates: closures take no callbacks.
//~ ERROR W-FnValue @11
//~ UNCHECKED violation foreign-unwind
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
extern "C" fn call_it(n: Int, cb: fn(Int, Int) -> Int) -> Int { cb(n, 1) }
fn apply(g: fn() -> Unit, k: fn(fn() -> Unit) -> Int) -> Int { k(g) }
fn main() -> Unit {
    with t = Catch {
        apply(|| -> Unit { t.throw("x") }, |f: fn() -> Unit| -> Int { call_it(1, |a: Int, b: Int| -> Int { f(); a }) });
        ()
    }
}
//| |f: fn() -> Unit| -> Int { call_it(1, |a: Int, b: Int| -> Int { f(); a }) }

// corpus.md §5.T R-enum-fn-payload-extern ❌ W-FnValue
//~ ERROR W-FnValue @8
//~ UNCHECKED violation foreign-unwind
enum E: forget { F(fn() -> Unit) }
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
extern "C" fn call_it(n: Int, cb: fn(Int) -> Int) -> Int { cb(n) }
fn run(e: E) -> Int {
    match e { F(g) => call_it(1, |a: Int| -> Int { g(); a }) }
}
fn main() -> Int {
    with t = Catch {
        let r = run(F(|| -> Unit { t.throw("x") }));
        ()
    };
    0
}

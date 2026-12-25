// corpus.md §5.K.207 A-abort-guard-closure-with-parameter ✅ R-OnAbort: an `on_abort` block calls a function with a closure that has a parameter and a captured local of the block
// The guard is judged again on what is known where the abort is; the closure's parameter is the closure's alone. The op throws, so the guard runs. Trace `7`.
//~ OUTCOME value 1
//~ TRACE 7
fn run(f: fn(Int) -> Unit) -> Unit { f(7) }
handler Catch for Throw { raise throw(m: Str) { () } }
fn go[t: Throw]() -> Unit {
    t.throw("a") on_abort { let n = 1; run(|a: Int| -> Unit { if a +% n == 8 { event("7") } else { () } }) }
}
fn main() -> Int { with t = Catch { go[t]() }; 1 }

// corpus.md §5.K.207 R-explicit-drop-abort-by-the-closure-around ❌ W-ExplicitDrop: a closure calls another by name that aborts by the first one's own capability, while a guard value is live
// Found by selfhost/fuzz (100188367): the self-hosted check took every closure's own capability to be given at the call.
//~ ERROR W-ExplicitDrop @8
//~ UNCHECKED violation explicit-drop
struct Guard: destruct {} drop { event("drop:guard") }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main() -> Unit { run(fn[t: Throw] || -> Unit { let g = Guard {};
    let h = || -> Unit { t.throw("x") }; h(); destroy g }) }
fn run(f: fn[t: Throw]() -> Unit) -> Unit { with t = Catch { f[t]() } }

// corpus.md §5.K.207 R-init-guard-at-a-callbacks-abort ❌ R-Init, R-Envelope: a callback aborts through a guard that reads what is set only after it
// Found by selfhost/fuzz (100088341): the self-hosted check judged the guard at the aborts that a unit's own acts take, and a callback's is its caller's.
//~ ERROR R-Init @9
//~ ERROR R-Envelope @13
//~ UNCHECKED ill-formed
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
fn helper(g: fn() -> Unit) -> Unit {
    let n: Int = uninit;
    { g() } on_abort { let k = n; () };
    n = 1;
    ()
}
fn main() -> Unit { with t = Catch { helper(|| -> Unit { t.throw("x") }) } }

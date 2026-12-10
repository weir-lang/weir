// corpus.md §5.K.60 R-envelope-trial-nested-guard-moved ❌ W-Move, R-Envelope: the trial abort at a callback call runs a guard holding a nested guard that reads a value the outer guard destroyed: the trial fails, and the nested guard is checked where it is written
// `callback_edges` checks the abort at `g()` as a trial (R-Envelope clause 9): the outer guard runs there, and the nested guard inside it, which no abort crosses, is checked on the state before its expression, after `destroy x`, a W-Move the trial counts (`check_on_abort` adds held write-site failures back to a trial). So `helper`'s envelope for `g` excludes A, passing an aborting closure is R-Envelope, and the outer guard, which no abort then crosses, reports the W-Move where it is written (decision 721).
//~ ERROR W-Move @8
//~ ERROR R-Envelope @12
struct B: destruct { n: Int } drop { () }
fn helper(g: fn() -> Unit) -> Unit {
    let x = B { n: 1 };
    { g() } on_abort { destroy x; { () } on_abort { let m = x.n; () } };
    destroy x
}
fn main[t: Throw]() -> Int {
    helper(|| -> Unit { t.throw("e") });
    0
}

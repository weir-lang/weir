// corpus.md §5.K.60 R-envelope-guard-fact-at-abort ❌ R-Envelope: a guard around a callback call divides by `d`, which the guarded expression zeroes before the call: an abort from the callback runs the guard on the facts there
// A guard is checked where each abort that crosses it runs (R-OnAbort clause 7), and an abort from `g()` crosses it, so `helper`'s envelope for `g` keeps A only if that abort, checked there as a trial, meets R-Edge (R-Envelope): there `d == 0`, so the guard's `div_proved(10, d)` fails R-OverflowFact, the envelope excludes A, and passing an aborting closure is R-Envelope. Before decision 721 the envelope came from a predicate over the guard's names and owners (`admitted_edges`), which read no facts: the program was accepted and its run divided by zero (hole, found by the control-conformance oracle: the guard ran at `g()`, a point the check never ran it at). Fact monitor.
//~ ERROR R-Envelope @11
//~ UNCHECKED violation fact
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
fn helper(g: fn() -> Unit) -> Unit {
    let d = 1;
    { d = 0; g() } on_abort { let q = div_proved(10, d); () };
    ()
}
fn main() -> Unit { with t = Catch { helper(|| -> Unit { t.throw("x") }) } }

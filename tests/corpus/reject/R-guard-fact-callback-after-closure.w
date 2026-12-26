// corpus.md §5.K.207 R-guard-fact-callback-after-closure ❌ R-Envelope: as R-envelope-guard-fact-at-abort, `d` zeroed by a closure called by its name before the callback is
// Two calls inside the guard may abort, the closure's and the callback's, and each is judged by itself. Found by selfhost/fuzz, as a mutant of that case.
//~ ERROR R-Envelope @11
//~ UNCHECKED violation fact
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
fn helper(g: fn() -> Unit) -> Unit {
    let d = 1;
    { let h = || -> Unit { d = 0; }; h(); g() } on_abort { let q = div_proved(10, d); () };
    ()
}
fn main() -> Unit { with t = Catch { helper(|| -> Unit { t.throw("x") }) } }

// corpus.md §5.K.59 A-envelope-nested-guards-inner-reads ✅ R-Envelope: a callback called under two guards, the inner reading `x` and the outer destroying it, may abort: the inner guard runs first
// As R-callback-nested-guards with the inner guard only reading `x`: an abort from `g` runs the inner guard, then the outer one, so the abort at `g()`, checked as a trial (`callback_edges`; `admitted_edges` before decision 721), runs the guards in force innermost first and `x` is still owned when the inner guard reads it; `helper`'s envelope for `g` keeps A. Trace `drop, caught`. (kills `src/check/edges.rs:2196:22: replace ctx.guards.iter().rev() with ctx.guards.iter() [iter.remove_rev]`)
//~ OUTCOME value ()
//~ TRACE drop, caught
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
struct G: destruct { n: Int } drop { event("drop") }
fn helper(g: fn() -> Unit) -> Unit {
    let x = G { n: 1 };
    { { g() } on_abort { let k = x.n; () }; () } on_abort { destroy x; };
    destroy x
}
fn main() -> Unit { with t = Catch { helper(|| -> Unit { t.throw("x") }) } }

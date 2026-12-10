// corpus.md §5.K.59 A-envelope-guard-shadowed-uninit-copy ✅ R-Envelope: a guard around a callback call names an uninitialised copy local `n` (its own `let n` shadows it): a copy local counts as owned
// The guard's names are looked up where the guard is written, so it names the outer `n`, a copy local not yet initialised and so not owned there; the abort at `g()`, checked as a trial (`callback_edges`, R-Envelope clause 9; `admitted_edges` before decision 721), counts a copy local as owned (it is never dead, R-Init judges its reads), so `helper`'s envelope for `g` keeps A. Trace `caught`. (kills `src/check/edges.rs:2193:13: replace self.is_copy(&ctx....gone.contains(&id)) with ((flow.get(id)...contains(&id))) [logical.or_remove_left]`)
//~ OUTCOME value ()
//~ TRACE caught
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
struct G: destruct { n: Int } drop { event("drop") }
fn helper(g: fn() -> Unit) -> Unit {
    let n: Int = uninit;
    { g() } on_abort { let n = 3; let k = n; () };
    n = 1;
    ()
}
fn main() -> Unit { with t = Catch { helper(|| -> Unit { t.throw("x") }) } }

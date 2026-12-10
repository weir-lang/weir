// corpus.md §5.K.59 R-envelope-guard-borrow-referent-destroyed ❌ R-Envelope: a guard around a callback call reads through `r = &z`, and `z` is destroyed before the call
// A local a guard in force names must not depend on lost storage either (`unwind`'s `lost_dep`, over the local's own origins, in the abort at `g()` checked as a trial, `callback_edges`; `admitted_edges`' `lost` before decision 721): `r` borrows `z`, destroyed before `g()`, so `helper`'s envelope for `g` excludes A and passing an aborting closure is R-Envelope. Object-liveness monitor. (kills `src/check/edges.rs:2189:58: replace id with (id) + 1 [expr.increment]`, `src/check/edges.rs:2197:49: replace owned(id, &gone) && !lost(id) with (owned(id, &gone)) [logical.and_remove_right]`)
//~ ERROR R-Envelope @13
//~ UNCHECKED violation object-liveness
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
struct G: destruct { n: Int } drop { event("drop") }
fn helper(g: fn() -> Unit) -> Unit {
    let z = G { n: 1 };
    let r = &z;
    { destroy z; g() } on_abort { let k = r.n; () };
    ()
}
fn main() -> Unit { with t = Catch { helper(|| -> Unit { t.throw("x") }) } }

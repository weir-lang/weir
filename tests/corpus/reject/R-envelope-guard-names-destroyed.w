// corpus.md §5.K.59 R-envelope-guard-names-destroyed ❌ R-Envelope: a guard around a callback call reads `x`, destroyed before the call, and a copy `y`: an abort from the callback would read a destroyed `x`
// Every local a guard in force names must be owned for an abort from `g` to run it, a non-copy one among them not moved or destroyed (the abort at `g()` checked as a trial, `callback_edges`; `admitted_edges` before decision 721): `x` is destroyed before `g()`, so `helper`'s envelope for `g` excludes A and passing an aborting closure is R-Envelope; `y`, a copy, still counts as owned. Object-liveness monitor. (kills `src/check/edges.rs:2193:50: replace flow.get(id) && !gone.contains(&id) with (!gone.contains(&id)) [logical.and_remove_left]`, `src/check/edges.rs:2197:22: replace g.touched.iter().a...gone) && !lost(id)) with g.touched.iter...) && !lost(id)) [iter.all_to_any]`)
//~ ERROR R-Envelope @13
//~ UNCHECKED violation object-liveness
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
struct G: destruct { n: Int } drop { event("drop") }
fn helper(g: fn() -> Unit) -> Unit {
    let x = G { n: 1 };
    let y = 2;
    { destroy x; g() } on_abort { let k = x.n; let j = y; () };
    ()
}
fn main() -> Unit { with t = Catch { helper(|| -> Unit { t.throw("x") }) } }

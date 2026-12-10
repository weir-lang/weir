// corpus.md §5.K.62 A-guard-clause-escape-transitive ✅ R-OnAbort: `Wrap`'s `fallible` clause performs `d.decode()`, whose clause raises through `t`: the guard inside `Dec`'s body and the one around `Dec`'s `with` both run for an abort at `g.get()`
// Both clauses run on their perform sites, so the abort to `t` leaves `Dec`'s clause inside `Wrap`'s, which runs at `g.get()`: `Wrap`'s escapes at that `with` take what the `Dec` instance it was given escapes with by `decode` (`site_eff`, `CapInfo::escapes`; decision 724). The inner guard is crossed by `Wrap`'s own escape to `h` as well; the outer one only by `Dec`'s, to `t`. Before decision 724 the check ran the inner guard where `g`'s `with` took `Wrap`'s escape, and the oracle read that run at `g.get()`, an unconformed run. Trace `inner, outer, caught`.
//~ OUTCOME value 0
//~ TRACE inner, outer, caught
effect D { fallible op decode() -> Int; }
effect W { fallible op get() -> Int; }
handler Dec[t: Throw] for D { fallible decode() { t.throw("x"); 1 } }
handler Wrap[d: D] for W { fallible get() { d.decode() } }
handler Catch for Throw { raise throw(m: Str) { event("caught"); 0 } }
fn main() -> Int {
    with t = Catch {
        {
            with h = Dec[t] { { with g = Wrap[h] { g.get() } } on_abort { event("inner") } }
        } on_abort { event("outer") }
    }
}

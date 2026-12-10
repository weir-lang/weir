// corpus.md §5.K.60 A-guard-clause-escape-at-perform ✅ R-OnAbort: a `fallible` clause raises through the `Throw` its handler was given: the guard around the `with` and the one inside its body both run for an abort at `h.decode()`
// A clause that runs on its perform site takes its escapes, the aborts it takes through the capabilities its handler was given, where its op is performed (`CapInfo::escapes`, R-Conform clause 3; decision 724; until then the `with` took them, decision 721), so the guard outside the `with` is checked as crossed at `h.decode()`, as the one inside the body is by the op's own A edge. The control-conformance oracle reads both runs there. Renamed from A-guard-clause-escape-at-with. Trace `outer, caught, inner, caught`.
//~ OUTCOME value 0
//~ TRACE outer, caught, inner, caught
effect D { fallible op decode() -> Int; }
handler Dec[t: Throw] for D { fallible decode() { t.throw("x"); 1 } }
handler Catch for Throw { raise throw(m: Str) { event("caught"); 0 } }
fn outer() -> Int { with t = Catch { { with h = Dec[t] { h.decode() } } on_abort { event("outer") } } }
fn inner() -> Int { with t = Catch { with h = Dec[t] { { h.decode() } on_abort { event("inner") } } } }
fn main() -> Int { outer() +% inner() }

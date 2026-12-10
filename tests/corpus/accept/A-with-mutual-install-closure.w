// corpus.md §5.A A-with-mutual-install-closure ✅ two handlers install each other, one inside a closure its clause calls (R-With: recursion through published summaries)

// `HA`'s clause installs `HB` inside a closure it calls, and `HB`'s clause installs `HA`: `HA` and `HB` are one component of instances checked in rounds against each other's published summaries (R-With clause 4, decision 334; before it, each `with` of either handler was R-With, a cycle of per-`with` rechecks). `HB`'s `with` of `HA` performs nothing, so the run ends.
//~ OUTCOME value 1
effect A { tail op a() -> Int; }
effect B { tail op b() -> Int; }
handler HA for A { tail a() { let f = || -> Int { with x = HB { x.b() } }; f() } }
handler HB for B { tail b() { with y = HA { 1 } } }
fn main() -> Int { with r = HA { r.a() } }

// corpus.md §5.A A-with-clause-installs-other ✅ a clause installs another handler, whose clauses do not install the first (R-With)

// The neighbour of A-with-mutual-install-closure without the cycle: `HA`'s clause installs `HB`, inside a closure, and `HB` installs nothing.
//~ OUTCOME value 2
effect A { tail op a() -> Int; }
effect B { tail op b() -> Int; }
handler HA for A { tail a() { let f = || -> Int { with x = HB { x.b() +% 1 } }; f() } }
handler HB for B { tail b() { 1 } }
fn main() -> Int { with r = HA { r.a() } }

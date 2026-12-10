// corpus.md §5.L.12 R-handler-dup-clause ❌ W-Name

// A handler has two clauses for `e`: one would be silently unused.
//~ ERROR W-Name @6
effect E { tail op e() -> Int; }
handler H for E { tail e() { 1 } tail e() { 2 } }
fn main() -> Int { with c = H { c.e() } }
//| effect E { tail op e() -> Int; }
//| handler H for E { tail e() { 1 } tail e() { 2 } }
//| fn main() -> Int { with c = H { c.e() } }

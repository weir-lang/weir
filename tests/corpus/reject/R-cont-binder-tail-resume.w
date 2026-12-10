// corpus.md §5.M.1 R-cont-binder-tail-resume ❌ W-Cont

// A `tail` clause binds no continuation (W-Cont); resuming the ill-typed binder reports nothing more.
//~ ERROR W-Cont @7
//~ UNCHECKED ill-formed
effect Get { tail op get() -> Int; }
handler H for Get { tail get() cont k { resume k(1) } }
fn main() -> Int { with g = H { g.get() } }

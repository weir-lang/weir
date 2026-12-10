// corpus.md §5.M.1 R-with-cap-errors ❌ W-Arity, W-Name, R-UnusedCap

// A `with` resolves its handler's capabilities and supplies exactly the declared ones.
//~ ERROR R-UnusedCap @9
//~ ERROR W-Arity @10
//~ ERROR W-Name @10
//~ UNCHECKED ill-formed
effect Get { tail op get() -> Int; }
handler H[t: Throw] for Get { tail get() { 1 } }
fn main() -> Int { with g = H[zz] { g.get() } +% with g = H { g.get() } }

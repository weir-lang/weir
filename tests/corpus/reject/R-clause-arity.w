// corpus.md §5.M.1 R-clause-arity ❌ W-Arity

// A clause binds exactly its op's parameters.
//~ ERROR W-Arity @7
//~ UNCHECKED ill-formed
effect Get { tail op get(x: Int) -> Int; }
handler H for Get { tail get() { 1 } }
fn main() -> Int { with g = H { g.get(1) } }

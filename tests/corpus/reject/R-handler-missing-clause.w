// corpus.md §5.M.3 R-handler-missing-clause ❌ R-Conform

// A handler implements every op of its effect.
//~ ERROR R-Conform @6
effect Get { tail op get() -> Int; tail op put() -> Int; }
handler H for Get { tail get() { 1 } }
fn main() -> Int { with g = H { g.get() } }

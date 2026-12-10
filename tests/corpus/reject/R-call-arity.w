// corpus.md §5.M.1 R-call-arity ❌ W-Arity

// A call supplies exactly the declared capabilities and arguments.
//~ ERROR W-Arity @7
//~ UNCHECKED ill-formed
fn f(x: Int) -> Int { x }
fn main() -> Int { f(1) +% f(1, 2) }

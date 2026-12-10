// corpus.md §5.M.1 R-extern-call-caps ❌ W-Arity

// An extern function takes no capability list.
//~ ERROR W-Arity @6
extern "C" fn e(n: Int) -> Int { n }
fn main[t: Throw]() -> Int { e[t](1) }

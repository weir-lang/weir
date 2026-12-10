// corpus.md §5.L.3 R-abort-closure-live ❌ R-Edge

// Calling the closure takes its `abort` in the clause while linear `t` is live (linear monitor). Calling the closure takes its `abort` edge in the clause, where linear `t` is live and unguarded.
//~ ERROR R-Edge @8
//~ UNCHECKED violation linear
struct Tok: linear { n: Int }
effect E { fallible op op() -> Int; }
handler F for E { fallible op() { let t = Tok { n: 1 }; let f = || -> Int { abort(5) }; let x = f(); discard t; x } }
fn main() -> Int { with e = F { e.op() } }
//| fallible op() { let t = Tok { n: 1 }; let f = || -> Int { abort(5) }; let x = f(); discard t; x }

// corpus.md §5.L.3 R-abort-clause-linear ❌ R-Edge

// `abort` unwinds the clause to its `with` with linear `t` live and unguarded (linear monitor).
//~ ERROR R-Edge @8
//~ UNCHECKED violation linear
struct Tok: linear { n: Int }
effect E { fallible op op() -> Int; }
handler F for E { fallible op() { let t = Tok { n: 1 }; abort(0) } }
fn main() -> Int { with e = F { e.op() } }
//| handler F for E { fallible op() { let t = Tok { n: 1 }; abort(0) } }

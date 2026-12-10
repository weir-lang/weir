// corpus.md §5.L.3 A-abort-guarded ✅ R-Edge

// The guard consumes `t` when `abort` unwinds the clause (`value 0`).
//~ OUTCOME value 0
struct Tok: linear { n: Int }
effect E { fallible op op() -> Int; }
handler F for E { fallible op() { let t = Tok { n: 1 }; let x = abort(0) on_abort { discard t }; discard t; x } }
fn main() -> Int { with e = F { e.op() } }
//| fallible op() { let t = Tok { n: 1 }; let x = abort(0) on_abort { discard t }; discard t; x }

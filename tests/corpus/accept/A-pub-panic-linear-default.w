// corpus.md §5.P.3 A-pub-panic-linear-default ✅ `pub fn commit[p: Panic](i: Int) -> Int { let tx = Tx { n: i }; let v = idx[p](i); discard tx; v }` holds a linear `Tx` across a call that may panic and declares nothing

// `commit`'s undeclared `panic` is inferred to be `terminal` (decision 16320), so the call takes no A edge. `commit[p](3) + commit[p](10)` under the root `Panic` halts. Halt "oob", trace `fatal:oob`. Before decision 141, R-Bound at the parameter (`p.panic: terminal` to declare).
//~ OUTCOME halt "oob"
//~ TRACE fatal:oob
struct Tx: linear { n: Int }
pub fn idx[p: Panic](i: Int) -> Int { if i > 9 { p.panic("oob") } else { i } }
pub fn commit[p: Panic](i: Int) -> Int { let tx = Tx { n: i }; let v = idx[p](i); discard tx; v }
fn main[p: Panic]() -> Int { commit[p](3) +% commit[p](10) }

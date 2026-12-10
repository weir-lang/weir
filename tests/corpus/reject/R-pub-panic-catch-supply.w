// corpus.md §5.P.3 R-pub-panic-catch-supply ❌ R-Bound

// A-pub-panic-linear-default's `commit` supplied `CatchPanic` (`raise`): R-Bound at the capability argument, naming the `pub` default and the adapter. Unchecked, the panic unwinds past the live `tx` (linear monitor). A-pub-panic-linear-default's `commit` supplied `CatchPanic` (`raise`): the `pub` default `panic: terminal` excludes it (decision 141). Unchecked, the panic unwinds past the live `tx`.
//~ ERROR R-Bound @10
//~ UNCHECKED violation linear
struct Tx: linear { n: Int }
handler CatchPanic for Panic { raise panic(m: Str) { event("caught"); 0 } }
pub fn idx[p: Panic](i: Int) -> Int { if i > 9 { p.panic("oob") } else { i } }
pub fn commit[p: Panic](i: Int) -> Int { let tx = Tx { n: i }; let v = idx[p](i); discard tx; v }
fn main() -> Int { with cp = CatchPanic { commit[cp](10) } }

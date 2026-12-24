// corpus.md §5.P.3 A-pub-panic-raise-inferred ✅ `pub fn idx[p: Panic]` declares no kind and holds nothing across its panic, so `CatchPanic` may be supplied

// A-pub-panic-raise-declared without the declaration: whether an undeclared `panic` must be `terminal` is inferred from the body (decision 16320, which revises 141), and this one needs no halt. Value 0, trace `caught`.
//~ OUTCOME value 0
//~ TRACE caught
handler CatchPanic for Panic { raise panic(m: Str) { event("caught"); 0 } }
pub fn idx[p: Panic](i: Int) -> Int { if i > 9 { p.panic("oob") } else { i } }
fn main() -> Int { with cp = CatchPanic { idx[cp](10) } }

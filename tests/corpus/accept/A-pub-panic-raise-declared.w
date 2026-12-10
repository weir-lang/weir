// corpus.md §5.P.3 A-pub-panic-raise-declared ✅ `pub fn idx[p: Panic { panic: raise }]` opts into recovery

// `CatchPanic` may be supplied and catches the panic. Value 0, trace `caught`. `idx` opts into recovery with `p: Panic { panic: raise }`, so `CatchPanic` may be supplied and catches the panic (decision 141).
//~ OUTCOME value 0
//~ TRACE caught
handler CatchPanic for Panic { raise panic(m: Str) { event("caught"); 0 } }
pub fn idx[p: Panic { panic: raise }](i: Int) -> Int { if i > 9 { p.panic("oob") } else { i } }
fn main() -> Int { with cp = CatchPanic { idx[cp](10) } }

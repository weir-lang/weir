// corpus.md §5.P.3 A-pub-panic-adapter ✅ R-pub-panic-catch-supply's caller installs `PanicIsFatal[f]` around the call inside its `CatchPanic`

// the adapter is `terminal`, so the panic aborts. Halt "oob", trace `fatal:oob`. R-pub-panic-catch-supply's caller holds `CatchPanic` and adapts it explicitly: `PanicIsFatal` installed around the call is `terminal`, so the panic aborts instead of unwinding (decision 141).
//~ OUTCOME halt "oob"
//~ TRACE fatal:oob
struct Tx: linear { n: Int }
handler CatchPanic for Panic { raise panic(m: Str) { event("caught"); 0 } }
pub fn idx[p: Panic](i: Int) -> Int { if i > 9 { p.panic("oob") } else { i } }
pub fn commit[p: Panic](i: Int) -> Int { let tx = Tx { n: i }; let v = idx[p](i); discard tx; v }
fn main[f: Fatal]() -> Int { with cp = CatchPanic { with q = PanicIsFatal[f] { commit[q](10) } } }

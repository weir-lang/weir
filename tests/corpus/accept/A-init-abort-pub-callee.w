// corpus.md §5.P.3 A-init-abort-pub-callee ✅ a clause and a private function call a `pub` function that may panic while storage is partly set

// `idx` publishes no halt (decision 16320), so the abort is each caller's own to rule out: R-Init at an abort is blamed on its edge (decision 16323), and both are inferred to need a `Panic` that halts. Found by review. Value 5.
//~ OUTCOME value 5
struct Tx: linear { n: Int }
struct Two: linear { t: Tx, v: Int }
pub fn idx[p: Panic](i: Int) -> Int { if i > 9 { p.panic("oob") } else { i } }
effect Ask { fallible op may(i: Int) -> Int; }
handler H[p: Panic] for Ask {
    fallible may(i: Int) { let w: Two = uninit; w.t = Tx { n: i }; w.v = idx[p](i); match w { Two(t, v) => { discard t; v } } }
}
fn private[p: Panic](i: Int) -> Int { let w: Two = uninit; w.t = Tx { n: i }; w.v = idx[p](i); match w { Two(t, v) => { discard t; v } } }
fn main[p: Panic]() -> Int { with h = H[p] { h.may(3) +% private[p](2) } }

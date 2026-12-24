// corpus.md §5.P.3 A-init-abort-panic-halts ✅ two `pub` functions panic while storage is partly set or an `&out` parameter holds a linear value, and declare no kind

// R-Init at an abort is blamed on the abort's edge (decision 16323), so each function's undeclared `panic` is inferred to be `terminal` and the abort that would leave the storage so is not taken. Reported without blame, both were R-Init once the `pub` default stopped assuming the halt (decision 16320). Value 3.
//~ OUTCOME value 3
struct Tx: linear { n: Int }
struct Two: linear { t: Tx, v: Int }
pub fn two[p: Panic](i: Int) -> Int {
    let w: Two = uninit;
    w.t = Tx { n: 0 };
    w.v = if i > 9 { p.panic("s") } else { i };
    match w { Two(t, v) => { discard t; v } }
}
pub fn fill[p: Panic](o: &out Tx, i: Int) -> Unit { *o = Tx { n: 1 }; if i > 9 { p.panic("s") } else { () } }
fn main[p: Panic]() -> Int { let t: Tx = uninit; fill[p](&mut t, 1); discard t; two[p](3) }

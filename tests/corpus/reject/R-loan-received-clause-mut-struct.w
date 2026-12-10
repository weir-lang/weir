// corpus.md §5.S.2 R-loan-received-clause-mut-struct ❌ R-Loan: a clause receiving `&mut S2` (`S2 { r: &mut Int }`) borrows `(*x).r` shared, writes through it, then reads through the borrow (hole 7133: G2)
// `(*x).r` holds an `&mut` made outside the clause; the write through it lands on its stand-in and ends `y`'s loan (R-Loan clause 15). Before, the clause had no node for the `&mut` a field of its parameter's referent holds. Unchecked, frozen-referent reports `**y`. Witness: spikes/r7100-entry/s-clause-mS.w (cell G2, spikes/r7100-entry/entry-audit.md).
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
effect Poke { tail op poke(x: &mut S2) -> Int; }
handler HP for Poke {
    tail poke(x: &mut S2) {
        let y = &(*x).r;
        *(*x).r = 5;
        **y
    }
}
fn main() -> Int {
    let n = 0;
    let s2 = S2 { r: &mut n };
    with c = HP { c.poke(&mut s2) }
}

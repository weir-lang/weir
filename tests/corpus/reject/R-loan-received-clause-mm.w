// corpus.md §5.S.2 R-loan-received-clause-mm ❌ R-Loan: a clause receiving `&mut &mut Int` borrows `*x` shared, writes `**x`, then reads through the borrow (hole 7133, the EntryAudit of round r7100: G1)
// The clause receives `x` as a function does (decision 7130): a stand-in for `*x` and one for the `Int` its `&mut` reaches, so `**x = 5` ends `v`'s loan of `*x` (R-Loan clause 15) and `**v` is R-Loan. Before, the clause's hand-copied parameter block made no node behind `*x`, so the write ended nothing. Unchecked, frozen-referent reports the read. Witness: spikes/r7100-entry/l-clause-mm.w (cell G1, spikes/r7100-entry/entry-audit.md).
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
effect Poke { tail op poke(x: &mut &mut Int) -> Int; }
handler HP for Poke {
    tail poke(x: &mut &mut Int) {
        let v = &*x;
        **x = 5;
        **v
    }
}
fn main() -> Int {
    let n = 0;
    let m = &mut n;
    with c = HP { c.poke(&mut m) }
}

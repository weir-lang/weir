// corpus.md §5.S.2 R-loan-received-dyn-mmm ❌ R-Loan: a `dyn` literal receiving `&mut &mut &mut Int` borrows `**x` shared, writes `***x`, then reads through the borrow (hole 7132: G4)
// The literal's parameter gets one stand-in per borrow position, so the write through the third `&mut` ends `v`'s loan. Unchecked, frozen-referent reports `**v`. Witness: spikes/r7100-entry/s-dyn-mmm.w (cell G4, spikes/r7100-entry/entry-audit.md).
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
fn main[al: Alloc]() -> Int {
    let n = 0;
    let m = &mut n;
    let mm = &mut m;
    let d = dyn[al] |x: &mut &mut &mut Int| -> Int {
        let v = &**x;
        ***x = 5;
        **v
    };
    let r = d(&mut mm);
    destroy[al] d;
    r
}

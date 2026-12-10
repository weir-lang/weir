// corpus.md §5.S.2 R-loan-handle-rc-holder-write-box ❌ R-Loan, W-Type: the box `n` replaced and freed through the `&mut n` an `Rc` holds, reached through `w = &b`, while `s = &*n` is read after (hole 6723)
// `replace((*w).r, …)` writes `n` (R-Loan clause 15), which ends `s`'s loan; before decision 6723 the operand's target was `b` and the program was accepted, a use after free that object-liveness reports unchecked.
//~ ERROR R-Loan @12
//~ ERROR W-Type @12
//~ UNCHECKED violation object-liveness
struct SB: forget { r: &mut Box[heap] Int }
fn main[al: Alloc, f: Free]() -> Int {
    let n = new[al] (1);
    let b = rc[al](SB { r: &mut n });
    let w = &b;
    let s = &*n;
    let old = replace((*w).r, new[al] (5));
    destroy[f] old;
    let x = *s;
    destroy b;
    destroy[f] n;
    x
}

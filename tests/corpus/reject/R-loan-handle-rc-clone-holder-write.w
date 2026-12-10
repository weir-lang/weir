// corpus.md §5.S.2 R-loan-handle-rc-clone-holder-write ❌ W-Type: a write through the `&mut n` an `Rc` clone made through `w = &b` holds, then a read through `w` (hole 6723)
// W-Type rejects the write through the clone's `&mut n` (W-Type clause 15), the one report; R-Loan's at the read through `w`, where the write landed on `n` (`own_exclusive`) and ended `w`'s loan, which `d` held too, went with decision 7770.
//~ ERROR W-Type @11
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let w = &b;
    let d = rc_clone(w);
    *d.r = 5;
    let x = *(*w).r;
    destroy d;
    destroy b;
    x
}

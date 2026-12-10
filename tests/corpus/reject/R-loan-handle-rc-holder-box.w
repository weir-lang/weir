// corpus.md §5.S.2 R-loan-handle-rc-holder-box ❌ W-Type: as R-loan-handle-rc-holder, the box `n` replaced and destroyed through the stored `&mut` while a borrow into it taken through `w = &b` is read after (hole 6581, witness 6583)
// `p` borrows the old box's contents through `w = &b`; W-Type rejects `replace(b.r, …)`'s copy of the `&mut` stored in `b`'s payload (W-Type clause 15), the one report: R-Loan's at `*p`, the use of `b.r` ending `p`'s reborrow (decision 6581), went with decision 7770. Unchecked, the old box is destroyed before `*p` reads it (object-liveness: debugging.md's `-box` form for a write the frozen-referent monitor does not see past a handle).
//~ ERROR W-Type @11
//~ UNCHECKED violation object-liveness
struct S2: forget { r: &mut Box[heap] Int }
fn main[al: Alloc, f: Free]() -> Int {
    let n = new[al] (1);
    let b = rc[al](S2 { r: &mut n });
    let w = &b;
    let p = &**(*w).r;
    let old = replace(b.r, new[al] (5));
    destroy[f] old;
    let x = *p;
    destroy b;
    destroy[f] n;
    x
}

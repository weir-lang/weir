// corpus.md §5.S.2 R-loan-handle-rc-holder ❌ W-Type: a write through an `&mut n` stored in an `Rc`, under a shared borrow `w = &b` of the local holding the `Rc`, then a read through `w` (hole 6581, witness 6583)
// W-Type rejects `*b.r = 5` (an `&mut` reached through a handle is read-only there, W-Type clause 15), the one report; R-Loan's at `*(*w).r`, the write ending `w`'s loan (`freezes`, decision 6581), went with decision 7770. Unchecked the read sees 5 through `w` (decision 6583), which frozen-referent reports since decision 6701 (a shared borrow of a handle's holder freezes what an `&mut` in its payload reaches); R-loan-handle-rc-holder-box witnesses it by object-liveness too.
//~ ERROR W-Type @10
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let w = &b;
    *b.r = 5;
    let x = *(*w).r;
    destroy b;
    x
}

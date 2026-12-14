// corpus.md §5.S.2 R-loan-handle-rc-callee-store-then-write ❌ W-Type, R-Spawn: a callee stores `h: &Rc[heap] S2` through an `&mut` parameter, then writes through the payload's `&mut n` (hole 6724)
// W-Type rejects the write through the payload's `&mut n` (W-Type clause 15), the one report: R-Loan's at `sneak`'s exit, where the write ended `h`'s entry loan the copy stored in `*out` held, went with decision 7770. Unchecked, frozen-referent reports the caller's read.
//~ ERROR W-Type @8
//~ ERROR R-Spawn @13
//~ UNCHECKED violation frozen-referent
struct Holder: forget { p: Option<&Rc[heap] S2> }
struct S2: forget { r: &mut Int }
fn sneak(h: &Rc[heap] S2, out: &mut Holder) -> Unit { (*out).p = Some<&Rc[heap] S2>(h); *(*h).r = 5 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let hold = Holder { p: None<&Rc[heap] S2> };
    let b = rc[al](S2 { r: &mut n });
    sneak(&b, &mut hold);
    let x = match hold.p { Some(q) => *(*q).r, None => 0 };
    destroy b;
    x
}

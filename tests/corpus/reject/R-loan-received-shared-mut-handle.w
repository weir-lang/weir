// corpus.md §5.S.2 R-loan-received-shared-mut-handle ❌ W-Type, R-Spawn: a function receives `& &mut Rc[heap] S2`, writes through the `&mut` the handle's payload holds, then reads it through the parameter (hole 7317, found by the depth matrix spikes/r7100-loan/depth/)
// The shared position `x` freezes everything it reaches, the handle's payload and what its `&mut` points to among it, so W-Type rejects the write, that `&mut` being read-only there (W-Type clause 15), the one report. The type walk that made `x` lend its stand-in (`handle_mut_borrow`, and `interior_mut_borrow` behind `has_mut_borrow`) once stopped at the `&mut` held behind the `&`, so `x` lent nothing and the read after the write was accepted, at base and master too; hole 7317 read through that `&mut` as through an `&`, and R-Loan reported the read until decision 7770 deleted the route. Unchecked, frozen-referent reports the read.
//~ ERROR W-Type @8
//~ ERROR R-Spawn @15
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn f(x: & &mut Rc[heap] S2) -> Int {
    *(***x).r = 5;
    *(***x).r
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let m = &mut b;
    let v = f(&m);
    destroy b;
    v
}

// corpus.md §5.S.2 R-loan-handle-rc-callee-holder-write ❌ W-Type, R-Spawn: a callee given `h: &Rc[heap] S2` writes through the `&mut n` the payload holds, then reads through `h` (hole 6724, found by review)
// Inside `wr`, `h`'s borrow is the caller's loan of `b`, which freezes what the payload's `&mut n` points to (decision 6701). W-Type rejects the write through that `&mut` (read-only past the handle, W-Type clause 15), the one report: R-Loan's at `*(*h).r`, where the write ended `h`'s entry loan (`param_loan`), went with decision 7770. Unchecked, frozen-referent reports the read.
//~ ERROR W-Type @7
//~ ERROR R-Spawn @11
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn wr(h: &Rc[heap] S2) -> Int { *(*h).r = 5; *(*h).r }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let x = wr(&b);
    destroy b;
    x
}

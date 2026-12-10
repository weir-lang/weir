// corpus.md §5.S.2 R-loan-received-glue-deep-block ❌ W-Type: drop glue whose field is `& &Rc[heap] S2` reborrows the `&mut` two shared positions below `self`, then copies it out through a block (`let q = { (**self.h).r }`) and writes through the copy, then reads the reborrow (hole 7315, finding 7313)
// A value read out of a path of `self` held only `*self` and its entry loan (`state_read_origins`), so the use of `(**self.h).r` (R-Loan clause 14, T3) found no received `&mut` below the shared stand-in `**self` (`received_reach` stops there), and a write through the copy landed on `*self` alone (`peel_shared`, since deleted, peeled `*self`'s entry loan to nothing). Hole 7315's fix made it hold what `*self` reaches at every depth (`read_origins`), so the use ended the reborrow, R-Loan. W-Type now rejects the copy of the `&mut` out of storage past the handle (W-Type clause 15), the one report (decision 7770). Base and master rejected it by the write; unchecked, frozen-referent reports the read.
//~ ERROR W-Type @11
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct Hd: forget { m: &mut Int }
fn wh(h: Hd) -> Unit { *h.m = 5 }
struct SG: destruct { h: & &Rc[heap] S2 } drop {
    let z = {
        let s = &*(**self.h).r;
        let q = { (**self.h).r };
        *q = 5;
        *s
    };
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let rb = &b;
    let v = {
        let sg = SG { h: &rb };
        destroy sg;
        0
    };
    destroy b;
    v +% n
}

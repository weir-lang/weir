// corpus.md §5.S.2 R-loan-received-glue-field-copy ❌ W-Type: R-loan-received-state-field-copy in drop glue (decision 7264)
// W-Type rejects the write through the copy's `&mut` (W-Type clause 15), the one report: R-Loan's at the read of `y`, the write ending the loan the struct held of what its fields borrow, went with decision 7770. Unchecked, frozen-referent reports the read of `y`.
//~ ERROR W-Type @8
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct SR: forget { h: &Rc[heap] S2 }
struct G: destruct { h: SR } drop {
    let y = self.h.h; *(*self.h.h).r = 5; let z = *(*y).r;
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let s = G { h: SR { h: &b } };
    destroy s;
    destroy b;
    0
}

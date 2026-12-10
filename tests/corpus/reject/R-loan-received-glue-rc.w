// corpus.md §5.S.2 R-loan-received-glue-rc ❌ W-Type: drop glue writes through the `&mut` an `Rc` reached by its field `h: &Rc[heap] S2` holds, then reads it through `self.h` (hole 7134: G7)
// W-Type rejects the write, an `&mut` reached through the handle being read-only there (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported the read: glue held `self.h`'s shared position as a loan from its caller, which the write ended. Unchecked, frozen-referent reports the read. Witness: spikes/r7100-entry/l-glue-rc.w (cell G7, spikes/r7100-entry/entry-audit.md).
//~ ERROR W-Type @7
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct S: destruct { h: &Rc[heap] S2 } drop {
    *(*self.h).r = 5;
    let z = *(*self.h).r;
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let s = S { h: &b };
    destroy s;
    destroy b;
    n
}

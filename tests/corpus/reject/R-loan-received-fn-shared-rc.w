// corpus.md §5.S.2 R-loan-received-fn-shared-rc ❌ W-Type, R-Spawn: a function receiving `& &Rc[heap] S2` writes through the `&mut` the `Rc` holds, then reads it through `**x` (hole 7132: G3)
// W-Type rejects the write through the `&mut` past the handle (W-Type clause 15), the one report: R-Loan's at the read, the write ending the loans held at the shared positions above the handle, went with decision 7770. Unchecked, frozen-referent reports the read. Witness: spikes/r7100-entry/s-fn-sRc.w (cell G3, spikes/r7100-entry/entry-audit.md).
//~ ERROR W-Type @8
//~ ERROR R-Spawn @15
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn f(x: & &Rc[heap] S2) -> Int {
    *(**x).r = 5;
    *(**x).r
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let rb = &b;
    let v = f(&rb);
    destroy b;
    v
}

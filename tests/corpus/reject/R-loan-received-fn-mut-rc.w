// corpus.md §5.S.2 R-loan-received-fn-mut-rc ❌ W-Type, R-Spawn: a function receiving `&mut &Rc[heap] S2` writes through the `&mut` the `Rc` holds, then reads it through the same `*x` (hole 7132: G3)
// W-Type rejects the write through the `&mut` behind the handle (W-Type clause 15), the one report: R-Loan's at the read, the write ending the loan `*x` held from the caller, went with decision 7770. Unchecked, frozen-referent reports the read. Witness: spikes/r7100-entry/s-fn-mRc.w (cell G3, spikes/r7100-entry/entry-audit.md).
//~ ERROR W-Type @8
//~ ERROR R-Spawn @15
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn f(x: &mut &Rc[heap] S2) -> Int {
    *(**x).r = 5;
    *(**x).r
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let rb = &b;
    let v = f(&mut rb);
    destroy b;
    v
}

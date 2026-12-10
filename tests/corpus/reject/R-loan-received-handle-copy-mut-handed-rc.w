// corpus.md §5.S.2 R-loan-received-handle-copy-mut-handed-rc ❌ W-Type: R-loan-received-handle-copy-mut-handed over `&Rc[heap] S2`, the payload's `&mut` copy handed by `&mut q` to `wmv`, which hands `*m` to `mzs1` (hole 7378)
// W-Type rejects the copy `q = (*x).r`, an `&mut` copied out of storage reached past the handle (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported the call of `wmv`: the write behind `&mut q` landed where `*q = 5` does, past the entry loan of `*x`, which ended once the call had taken its operands. Finding 7378's witness (spikes/r7100-loan/closure-record/probes/f7378-fn-mcap.w) with the write one call deeper. Unchecked, frozen-referent reports the read.
//~ ERROR W-Type @8
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn mzs1(h: &mut Int, x: Int) -> Unit { *h = x }
fn wmv(m: &mut &mut Int) -> Unit { mzs1(*m, 5) }
fn f(x: &Rc[heap] S2) -> Int { let q = (*x).r; wmv(&mut q); *(*x).r }
fn main[al: Alloc]() -> Int { let n = 0; let b = rc[al](S2 { r: &mut n }); let v = f(&b); destroy b; v }

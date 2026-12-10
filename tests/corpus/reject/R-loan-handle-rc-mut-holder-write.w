// corpus.md §5.S.2 R-loan-handle-rc-mut-holder-write ❌ R-Loan, W-Type: a write through the `&mut n` an `Rc` holds, reached through `m = &mut b`, under a live `s = &n` (hole 6723)
// The `&mut n` lies behind `m`'s loan of `b`; the write lands where it points, `n`, and ends `s`'s loan.
//~ ERROR R-Loan @11
//~ ERROR W-Type @12
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let s = &n;
    let m = &mut b;
    *(*m).r = 5;
    let x = *s;
    destroy b;
    x
}

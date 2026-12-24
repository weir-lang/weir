// corpus.md §5.L.4 A-loan-loop-exchange ✅ value 7: the cursors of R-loan-loop-exchange, written through the last one and read through the one it was taken from, which ends it (decision 16263)
//~ OUTCOME value 7
fn main() -> Int {
    let a = 1; let c = 3;
    let r = &mut a; let k = &mut c;
    for i in 0..2 { k = &mut *r; r = &mut *k; };
    *r = 7;
    let e = &*k;
    *e
}

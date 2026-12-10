// corpus.md §5.S.2 A-loan-excl-closure-store-read ✅ R-loan-excl-closure-store's neighbour: `*r` read before `x` is written
// Value 6.
//~ OUTCOME value 6
fn main() -> Int {
    let x = 1;
    let y = 2;
    let r = &y;
    let rr = &mut r;
    let c = || -> Unit { *rr = &x; };
    c();
    let v = *r;
    x = 5;
    v +% x
}

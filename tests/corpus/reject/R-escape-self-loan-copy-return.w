// corpus.md §5.S.2 R-escape-self-loan-copy-return ❌ R-Escape: a `copy` pair whose borrow points at its own first field (`s._1 = &s._0`) returned from the frame that owns it (decision 10790)
// A copy of `s` leaves `s` owned, so only a route that ends `s` reaches the hole: the value returned reaches `s` (R-Store clause 1), which ends at `make`'s end (R-Escape clause 10). Rust refuses it (E0515). Unchecked, borrow-liveness reports `*p._1`.
//~ ERROR R-Escape @9
//~ UNCHECKED violation borrow-liveness
struct P: forget copy { _0: Int, _1: &Int }
fn make(x: &Int) -> P {
    let s = P { _0: 41, _1: x };
    s._1 = &s._0;
    return s;
}
fn main() -> Int {
    let x = 0;
    let p = make(&x);
    *p._1
}

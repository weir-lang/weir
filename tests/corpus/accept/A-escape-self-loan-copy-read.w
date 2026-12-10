// corpus.md §5.S.2 A-escape-self-loan-copy-read ✅ value 41: a `copy` pair whose borrow points at its own first field, copied to `t` and read through: `s` is still owned (decision 10790)
// `t = s` copies, so `t` depends on `s` (R-Store clause 1), which is owned at `*t._1` (R-Escape clause 9). Rust accepts it.
//~ OUTCOME value 41
struct P: forget copy { _0: Int, _1: &Int }
fn main() -> Int {
    let x = 0;
    let s = P { _0: 41, _1: &x };
    s._1 = &s._0;
    let t = s;
    *t._1
}

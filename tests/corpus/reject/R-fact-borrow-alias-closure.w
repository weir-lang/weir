// corpus.md §5.W.1 R-fact-borrow-alias-closure ❌ R-Loan, R-OverflowFact
// `r` and `w` reach the same `v`; `set` writes through `w`, so what it writes meets what `r` reaches and `r.len < 10` dies at `set()`; unchecked, `add_proved` overflows. Since decision 644 the `&mut v` taken while `&v` is live also ends that loan (R-Loan).
//~ ERROR R-Loan @12
//~ ERROR R-OverflowFact @12
//~ UNCHECKED violation fact
struct V: forget copy { len: u32, cap: u32 }
fn main() -> u32 {
    let v = V { len: 3u32, cap: 10u32 };
    let r = &v;
    let w = &mut v;
    let set = || -> Unit { w.len = 4294967295u32; };
    if r.len < 10u32 { set(); add_proved(r.len, 1u32) } else { 0u32 }
}

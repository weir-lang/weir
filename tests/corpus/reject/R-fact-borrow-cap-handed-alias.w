// corpus.md §5.W.1 R-fact-borrow-cap-handed-alias ❌ R-Loan
// `k` keeps `q.len < 10` across `b.bump()`: its capability and its borrow parameter are distinct storage. The call that hands `k` an instance writing `v` beside `&v` is what is rejected (R-Loan, *Handing*, since decision 644; decision 629's soundness argument); unchecked, `add_proved` in `k` overflows.
//~ ERROR R-Loan @14
//~ UNCHECKED violation fact
struct V: forget copy { len: u32, cap: u32 }
effect Bump { tail op bump() -> Unit; }
handler H(mut st: &mut V) for Bump { tail bump() { self.st.len = 4294967295u32; } }
fn k[b: Bump](q: &V) -> u32 {
    if q.len < 10u32 { b.bump(); add_proved(q.len, 1u32) } else { 0u32 }
}
fn main() -> u32 {
    let v = V { len: 3u32, cap: 10u32 };
    let q = &v;
    with b = H(&mut v) { k[b](q) }
}

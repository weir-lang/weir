// corpus.md §5.W.1 R-fact-borrow-handler-state-writes ❌ R-Loan, R-OverflowFact
// The instance `b` holds `&mut v` in its state and its clause writes `len` through it: what the perform runs writes what `q` reaches, so `q.len < 10` dies at `b.bump()` (decision 629); unchecked, `add_proved` overflows. Since decision 644 the `&mut v` taken while `&v` is live also ends that loan (R-Loan).
//~ ERROR R-Loan @13
//~ ERROR R-OverflowFact @13
//~ UNCHECKED violation fact
struct V: forget copy { len: u32, cap: u32 }
effect Bump { tail op bump() -> Unit; }
handler H(mut st: &mut V) for Bump { tail bump() { self.st.len = 4294967295u32; } }
fn main() -> u32 {
    let v = V { len: 3u32, cap: 10u32 };
    let q = &v;
    with b = H(&mut v) {
        if q.len < 10u32 { b.bump(); add_proved(q.len, 1u32) } else { 0u32 }
    }
}

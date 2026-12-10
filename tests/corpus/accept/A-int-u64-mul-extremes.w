// corpus.md §5.W A-int-u64-mul-extremes ✅ `saturating_mul`, `checked_mul` and `*%` on `u64` operands whose exact product passes `i128` (decision 557)
// The interpreter computed in `i128`, where `(2^64 - 2)^2` overflows: `saturating_mul` gave 0 in release and the interpreter panicked in debug. Here `saturating_mul` is `u64::MAX` (1), `checked_mul` is `None` (10), and `*%` keeps the product's low 64 bits, 4 (400). Value 411, as native.
//~ OUTCOME value 411
fn main() -> Int {
    let m = 18446744073709551614u64;
    let s = if saturating_mul(m, m) == 18446744073709551615u64 { 1 } else { 0 };
    let c = match checked_mul(m, m) {
        None => 10,
        Some(v) => 0,
    };
    let w = sat<u64, Int>(m *% m);
    s +% c +% w *% 100
}
//| let m: u64 = 18446744073709551614; saturating_mul(m, m) // u64::MAX; checked_mul(m, m) is None, m *% m is 4

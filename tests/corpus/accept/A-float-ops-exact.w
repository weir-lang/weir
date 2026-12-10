// corpus.md §5.W.21 A-float-ops-exact ✅ the float built-ins are IEEE 754 and correctly rounded: `0.1 + 0.2` is not `0.3`, `sqrt(2)²` is not 2, `fmul_add` rounds once, `frem` is exact, `-0.0 == 0.0` with its sign bit set
// Each check adds its bit when the IEEE result holds: `0.1 + 0.2 == 0.30000000000000004` (2), `fmul_add(r, r, -2)` differs from `r * r - 2` (8), `frem(7.5, 2.0) == 1.5` (16), the bits of `-0.0` are the sign bit alone (32), `-0.0 == 0.0` (64); `0.1 + 0.2 == 0.3` (1) and `r * r == 2.0` (4) do not hold. Value 122 (systems.md §1.7, decision 3863).
//~ OUTCOME value 122
fn flag(b: Bool, k: Int) -> Int { if b { k } else { 0 } }
fn main() -> Int {
    let s = fadd(0.1, 0.2);
    let r = fsqrt(2.0);
    let a = flag(s == 0.3, 1);
    let b = flag(s == 0.30000000000000004, 2);
    let c = flag(fmul(r, r) == 2.0, 4);
    let d = if fmul_add(r, r, fneg(2.0)) == fsub(fmul(r, r), 2.0) { 0 } else { 8 };
    let e = flag(frem(7.5, 2.0) == 1.5, 16);
    let f = flag(fto_bits(fneg(0.0)) == 9223372036854775808u64, 32);
    let g = flag(fneg(0.0) == 0.0, 64);
    a +% b +% c +% d +% e +% f +% g
}
//| let s = 0.1 + 0.2;
//| let d = flag(r.mul_add(r, -2.0) != r * r - 2.0, 8);
//| let e = flag(7.5 % 2.0 == 1.5, 16);

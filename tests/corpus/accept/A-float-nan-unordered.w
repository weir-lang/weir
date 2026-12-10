// corpus.md §5.W.21 A-float-nan-unordered ✅ a NaN is unordered: every comparison with it is false (so `n == n` is false), `fmin` ignores it, `fis_nan` sees it; infinities order as numbers
// `n = 0.0 / 0.0`. Bits: `n == n` false (`!=` holds, 1), `n < 1.0` and `n >= 1.0` both false (2), `fmin(n, 2.0) == 2.0` (4), `fis_nan(n)` (8), `1.0 / 0.0` above `1e308` and its negation below `0.0` (16). Value 31 (systems.md §1.7, decision 3863).
//~ OUTCOME value 31
fn flag(b: Bool, k: Int) -> Int { if b { k } else { 0 } }
fn main() -> Int {
    let n = fdiv(0.0, 0.0);
    let inf = fdiv(1.0, 0.0);
    let a = if n == n { 0 } else { 1 };
    let b = if n < 1.0 { 0 } else { if n >= 1.0 { 0 } else { 2 } };
    let c = flag(fmin(n, 2.0) == 2.0, 4);
    let d = flag(fis_nan(n), 8);
    let e = if inf > 1e308 { flag(fneg(inf) < 0.0, 16) } else { 0 };
    a +% b +% c +% d +% e
}
//| let n = 0.0 / 0.0;
//| let a = flag(n != n, 1);
//| let c = flag(n.min(2.0) == 2.0, 4);

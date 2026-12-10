// corpus.md §5.W.21 A-float-main-value ✅ a float outcome prints as its shortest round-tripping digits: `fmul_add(r, r, -2)` for `r = sqrt(2)` is `2.7343234630647693e-16`
// The fused product keeps the bits `r * r - 2` rounds away (that is `4.440892098500626e-16`); an exponent below -4 prints in `d.ddde<X>` form (`float::display`, decision 3863).
//~ OUTCOME value 2.7343234630647693e-16
fn main() -> f64 {
    let r = fsqrt(2.0);
    fmul_add(r, r, fneg(2.0))
}
//| let r = 2.0.sqrt();
//| r.mul_add(r, -2.0)

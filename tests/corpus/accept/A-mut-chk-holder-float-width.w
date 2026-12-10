// corpus.md §5.K.194 A-mut-chk-holder-float-width ✅ R-Loan: a store of `&x` (`x: f64`) into `p.a` reaches `q`, which `p.b` borrows; `q: &f32` cannot hold a borrow of an `f64`, so it gains no loan of `x` and the write to `x` while `q` is live is no conflict (decision 3886)
// Kills the deleted `(Ty::Float(s), Ty::Float(t))` arm of `may_same`, which took `f32` and `f64` for one type, so `q` gained `&x` and the write to `x` was R-Loan. Value 1.
//~ OUTCOME value 1
struct P: forget { a: &f64, b: &mut &f32 }
fn main() -> Int {
    let x = 2.0;
    let z = 1.0f32;
    let q = &z;
    let w = 0.5;
    let p = P { a: &w, b: &mut q };
    p.a = &x;
    x = 3.0;
    sat<f32, Int>(*q)
}

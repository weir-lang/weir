// corpus.md §5.K.194 R-mut-chk-store-float-borrow-escapes ❌ R-Escape: `*r = &x` stores a borrow of the inner `x: f64` into `q: &f64`, which outlives `x` (decision 3886)
// Kills `may_same`'s `s == t` on two float types replaced with `s != t`, under which `q` and `r` could not hold a borrow of an `f64`, so the store gained them nothing and `*q` read `x` after its block. Unchecked, a read of an ended local.
//~ ERROR R-Escape @11
//~ UNCHECKED violation borrow-liveness
fn main() -> Int {
    let z = 1.0;
    let q = &z;
    let r = &mut q;
    {
        let x = 2.0;
        *r = &x;
    };
    sat<f64, Int>(*q)
}

// corpus.md §5.K.207 R-loan-lost-pointer-store ❌ R-Loan: `&mut k` ends the loan `r` holds, and a store through `r`, which may lead to `h` or `k`, leaves what `h.m` borrows
// A pointer whose loan a write ended may still lead there, so a store through it takes no one place's borrows away (R-Loan clause 10, decision 16627).
//~ ERROR R-Loan @16
//~ ERROR R-Loan @17
//~ UNCHECKED violation noalias
struct H: forget { m: &mut Int, n: Int }
fn both(x: &mut Int, y: &mut Int) -> Int { *y = 5; *x }
fn main() -> Int {
    let b = 0;
    let c = 0;
    let z = 0;
    let h = H { m: &mut z, n: 3 };
    let k = H { m: &mut b, n: 3 };
    let r = if false { &mut h } else { &mut k };
    &mut k;
    r.m = &mut c;
    both(h.m, &mut z)
}

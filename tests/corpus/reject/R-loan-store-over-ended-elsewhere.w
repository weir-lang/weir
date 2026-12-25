// corpus.md §5.S.3 R-loan-store-over-ended-elsewhere ❌ R-Loan clause 28: `r` may point at `h` or `k`, so a store through it replaces neither's borrow for certain: `h.m` may still be the borrow of `h.n` the write ended
// A-loan-store-over-ended-pointed's neighbour, whose pointer has one place.
//~ ERROR R-Loan @19
//~ ERROR R-Loan @20
//~ UNCHECKED violation noalias
struct H: forget { m: &mut Int, n: Int }

fn both(x: &mut Int, y: &mut Int) -> Int { *x = 1; *y = 5; *x }

fn main() -> Int {
    let a = 0;
    let b = 0;
    let c = 0;
    let z = 0;
    let h = H { m: &mut z, n: 3 };
    let k = H { m: &mut b, n: 3 };
    let r = if coin() { &mut h } else { &mut k };
    z = 2;
    r.m = &mut c;
    both(h.m, &mut z)
}

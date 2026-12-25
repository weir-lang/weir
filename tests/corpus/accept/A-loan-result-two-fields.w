// corpus.md §5.S.3 A-loan-result-two-fields ✅ R-Loan clause 30: `two(&mut r.v, &mut r.w)`, `r` a call's `&mut` result: two fields of what one borrow points to
//~ OUTCOME value 3
struct T: forget { a: Int, b: Int }
struct N: forget { v: T, w: T, k: Int }
fn id(x: &mut N) -> &mut N { x }
fn two(x: &mut T, y: &mut T) -> Int { x.a = 1; y.b = 2; x.a +% y.b }
fn main() -> Int {
    let t = T { a: 1, b: 2 }; let u = T { a: 3, b: 4 };
    let n = N { v: t, w: u, k: 0 };
    let r = id(&mut n);
    two(&mut r.v, &mut r.w)
}

// corpus.md §5.S.3 R-footprint-field-a-let-names-written-past-it ❌ R-Loan: `f` names the `&mut` a field holds by a `let` and lends the name to one that writes past it: `f` writes what its parameter reaches, so the caller's shared borrow of that ends at the call (R-Footprint clause 12)
//~ ERROR R-Loan @6
struct S: forget { r: &mut Int, v: Int }
fn wr(m: &mut &mut Int) -> Unit { **m = 5; }
fn f(x: &mut S) -> Unit { let q = x.r; wr(&mut q); }
fn main() -> Int { let n = 4; let b = S { r: &mut n, v: 0 }; let c = &*b.r; f(&mut b); *c }

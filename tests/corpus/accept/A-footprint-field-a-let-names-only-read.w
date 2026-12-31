// corpus.md §5.S.3 A-footprint-field-a-let-names-only-read ✅ R-Footprint: a function that names the `&mut` a field holds by a `let`, and lends the name to one that only reads, writes nothing: the caller's shared borrow of the value outlives the call (value 4)
//~ OUTCOME value 4
struct S: forget { r: &mut Int, v: Int }
fn rd(m: &mut Int) -> Unit { let t = *m; }
fn rr(m: &mut &mut Int) -> Unit { let t = **m; }
fn f(x: &mut S) -> Unit { let q = x.r; rd(q); rr(&mut q); }
fn main() -> Int { let n = 4; let b = S { r: &mut n, v: 0 }; let c = &b; f(&mut b); *c.r +% c.v }

// corpus.md §5.S.2 R-loan-result-behind-mut-field ❌ R-Loan: as R-loan-result-behind-mut, the `&mut` held in a field of a parameter's referent: `p = get(&mut (*t).a)`, then `w = &(*(*t).a).b` taken and `*p` written before `*w` is read
// `get`'s result lends what the `&mut` in `(*t).a` points to, storage of `g`'s caller that no loan of `g` lends: the result's loan covers it whole, at no known path, as its `behind` (`result_loan`, decision 5375), so the shared borrow of its field `b` ends it. A loan at the argument's path `a` and an unknown step below, taken over the `&mut`'s referent as over `*t`, met only fields `a` below both and missed the borrow of `b` (mutation survivor `loans.rs:783:29`, decision 7383; spikes/r7100-loan/op-result/triage/field-routes.py row `fld-param-get-shb-XU`). Unchecked: frozen-referent at `*w`, which reads the 5 written through `p`.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct Pt: forget { a: Int, b: Int }
struct T: forget { a: &mut Pt, b: Int }
fn get(r: &mut &mut Pt) -> &mut Int { &mut (**r).b }
fn g(t: &mut T) -> Int {
    let p = get(&mut (*t).a);
    let w = &(*(*t).a).b;
    *p = 5;
    *w
}
fn main() -> Int {
    let x = Pt { a: 1, b: 2 };
    let t = T { a: &mut x, b: 3 };
    g(&mut t)
}

// corpus.md §5.S.2 A-loan-result-behind-mut-field-written-first ✅ value 5: R-loan-result-behind-mut-field's neighbour, `*p` written before `w = &(*(*t).a).b` is taken
// The result's loan of what the `&mut` in `(*t).a` points to ends at the shared borrow of its field `b`, after its last use, so the program is accepted (decision 7383). The unchecked run is quiet.
//~ OUTCOME value 5
struct Pt: forget { a: Int, b: Int }
struct T: forget { a: &mut Pt, b: Int }
fn get(r: &mut &mut Pt) -> &mut Int { &mut (**r).b }
fn g(t: &mut T) -> Int {
    let p = get(&mut (*t).a);
    *p = 5;
    let w = &(*(*t).a).b;
    *w
}
fn main() -> Int {
    let x = Pt { a: 1, b: 2 };
    let t = T { a: &mut x, b: 3 };
    g(&mut t)
}

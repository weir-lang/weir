// corpus.md §5.K.184 R-store-referent-type-field-mut ❌ R-Store clause 4: the boundary of A-store-referent-type-apart, the slot reached through an `&mut` field
// `P` reaches the `&Bool` of the `In` its field points to.
//~ ERROR R-Store @11
//~ UNCHECKED violation borrow-liveness
struct Tok: forget { b: Bool, x: Int }
struct In: forget { f: &Bool }
struct P: forget { m: &mut In, n: Int }
fn touch(p: &mut P, t: &Tok) -> Unit { (*(*p).m).f = &(*t).b; }
fn go(p: &mut P) -> Unit {
    let t = Tok { b: false, x: 4 };
    touch(p, &t);
}
fn main() -> Int {
    let z = true;
    let i = In { f: &z };
    let p = P { m: &mut i, n: 0 };
    go(&mut p);
    if *i.f { 1 } else { 0 }
}

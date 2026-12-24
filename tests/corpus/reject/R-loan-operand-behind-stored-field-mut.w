// corpus.md §5.S.4 R-loan-operand-behind-stored-field-mut ❌ R-Loan: a callee stores in `p` a shared borrow taken through the `&mut` that `&mut t` lends, and `p`'s slot lies behind an `&mut` of its own
//~ ERROR R-Loan @18
// The store lands in `i`, which `p.m` points to and which gains the loan as `p` does.
//~ UNCHECKED violation frozen-referent
struct Tok: forget { x: Int }
struct Mb: forget { m: &mut Tok }
struct In: forget { f: &Tok }
struct P: forget { m: &mut In }
fn touch(p: &mut P, a: &mut Mb) -> Unit { (*(*p).m).f = &*(*a).m; }
fn main() -> Int {
    let z = Tok { x: 7 };
    let u = Tok { x: 4 };
    let t = Mb { m: &mut u };
    let i = In { f: &z };
    let p = P { m: &mut i };
    touch(&mut p, &mut t);
    t.m.x = 5;
    (*(*p.m).f).x
}

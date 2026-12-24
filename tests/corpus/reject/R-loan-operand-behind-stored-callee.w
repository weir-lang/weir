// corpus.md §5.S.4 R-loan-operand-behind-stored-callee ❌ R-Loan: a callee stores in `p` a shared borrow taken through the `&mut` that `&mut t` lends, and a second callee writes through `t` (R-Loan clause 15)
//~ ERROR R-Loan @17
// As R-loan-operand-behind-stored-write, the write a call's.
//~ UNCHECKED violation frozen-referent
struct Tok: forget { x: Int }
struct Mb: forget { m: &mut Tok }
struct P: forget { f: &Tok }
fn touch(p: &mut P, a: &mut Mb) -> Unit { (*p).f = &*(*a).m; }
fn set(a: &mut Mb) -> Unit { (*a).m.x = 5; }
fn main() -> Int {
    let z = Tok { x: 7 };
    let u = Tok { x: 4 };
    let t = Mb { m: &mut u };
    let p = P { f: &z };
    touch(&mut p, &mut t);
    set(&mut t);
    (*p.f).x
}

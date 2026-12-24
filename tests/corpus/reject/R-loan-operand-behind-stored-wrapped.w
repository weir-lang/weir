// corpus.md §5.S.4 R-loan-operand-behind-stored-wrapped ❌ R-Loan: as R-loan-operand-behind-stored-write, the `&mut t` handed in a struct
//~ ERROR R-Loan @14
// What lies past an `&mut` an operand holds is lent as past one it is (R-Store clause 4; decision 15832).
//~ UNCHECKED violation frozen-referent
struct Tok: forget { x: Int }
struct Mb: forget { m: &mut Tok }
struct P: forget { f: &Tok }
struct W: forget { a: &mut Mb }
fn touch(p: &mut P, w: W) -> Unit { let a = w.a; (*p).f = &*(*a).m; }
fn main() -> Int {
    let z = Tok { x: 7 }; let u = Tok { x: 4 };
    let t = Mb { m: &mut u }; let p = P { f: &z };
    touch(&mut p, W { a: &mut t });
    t.m.x = 5; (*p.f).x
}

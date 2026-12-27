// corpus.md §5.D.1 R-loan-received-holder-moved ❌ R-Loan: `J { a: a, p: &*c }` moves received `a` beside a borrow through `c`, a copy of its `&mut`: the move ends what was taken through that, as it does for a holder made here (clauses 11, 14; decision 16738)
//~ ERROR R-Loan @6
//~ UNCHECKED violation frozen-referent
struct W: forget { w: &mut Int }
struct J: forget { a: W, p: &Int }
fn f(a: W) -> J { let c = a.w; J { a: a, p: &*c } }
fn main() -> Int { let o = 41; let j = f(W { w: &mut o }); *j.a.w = 5; *j.p }

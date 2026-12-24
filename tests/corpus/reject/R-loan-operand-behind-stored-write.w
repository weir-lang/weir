// corpus.md §5.S.4 R-loan-operand-behind-stored-write ❌ R-Loan: a callee stores in `p` a shared borrow taken through the `&mut` that `&mut t` lends, and a write through `t.m` follows (R-Loan clause 14, R-Store clause 4)
//~ ERROR R-Loan @16
// The operand's loan named `t` alone, which no field of `P` can borrow, so `p` dropped it and held only the loan `t.m` is, which a write through `t.m` spares. Accepted at 17c1399a7. The exclusive twin of R-loan-shared-holder-call-result-write (decision 15420).
//~ UNCHECKED violation frozen-referent
struct Tok: forget { x: Int }
struct Mb: forget { m: &mut Tok }
struct P: forget { f: &Tok }
fn touch(p: &mut P, a: &mut Mb) -> Unit { (*p).f = &*(*a).m; }
fn main() -> Int {
    let z = Tok { x: 7 };
    let u = Tok { x: 4 };
    let t = Mb { m: &mut u };
    let p = P { f: &z };
    touch(&mut p, &mut t);
    t.m.x = 5;
    (*p.f).x
}

// corpus.md §5.S.2 R-loan-two-phase-repoint-field ❌ R-Loan: `f(s.m, { s.m = &mut c; 0 })`: re-pointing a struct field is a weak update that keeps `b` among `s`'s origins, so base already ended `w`'s loan at the call; a neighbour pin of decision 8080 (R-Loan clause 16)
// Pins why field, holder-chain and `&mut m` re-points never showed the hole. Unchecked, `f` writes `b` while `w` reads it: frozen-referent.
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
struct S: forget { m: &mut Int }
fn f(m: &mut Int, n: Int) -> Int { *m = 5; n }
fn main() -> Int {
    let b = 1;
    let c = 2;
    let s = S { m: &mut b };
    let w = &*s.m;
    let r = f(s.m, { s.m = &mut c; 0 });
    r +% *w
}

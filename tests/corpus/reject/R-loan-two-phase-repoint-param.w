// corpus.md §5.S.2 R-loan-two-phase-repoint-param ❌ R-Loan: the source a function's `&mut` parameter `m`: `let w = &*m; f(m, { m = &mut c; 0 }); *w` in `g`; the call writes `m`'s referent, a stand-in no loan lends, through the reservation and ends `w`'s loan (R-Loan clauses 11, 16; decision 8080)
// Unchecked, `f` writes `main`'s `b` while `w` reads it: frozen-referent.
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
fn f(m: &mut Int, n: Int) -> Int { *m = 5; n }
fn g(m: &mut Int) -> Int {
    let c = 2;
    let w = &*m;
    let r = f(m, { m = &mut c; 0 });
    r +% *w
}
fn main() -> Int {
    let b = 1;
    g(&mut b)
}

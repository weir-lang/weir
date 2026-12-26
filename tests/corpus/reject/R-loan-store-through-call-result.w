// corpus.md §5.S.2 R-loan-store-through-call-result ❌ R-Loan: a store through a borrow that a call answered may be of any field of what it was lent, so it ends no loan of another
//~ ERROR R-Loan @10
//~ ERROR R-Loan @11
//~ UNCHECKED violation noalias
struct H: forget { m: &mut Int, b: &mut Int }
fn field(p: &mut H) -> &mut &mut Int { &mut p.m }
fn both(x: &mut Int, y: &mut Int) -> Int { *x = 1; *y = 2; *x }
fn main() -> Int {
    let z = 0; let w = 0; let c = 0; let h = H { m: &mut w, b: &mut z }; let r = field(&mut h); z = 2;
    *r = &mut c;
    both(h.b, &mut z)
}

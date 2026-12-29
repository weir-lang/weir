// corpus.md §5.K.208 R-loan-guard-ends-what-the-next-one-uses ❌ R-Loan: `v11` borrows `v1` whole while `v3` lends a field of it, and a guard past both writes `v1` and goes on through `v11`
// Found by breaking the self-hosted check: with a mutant of `guards` (lent.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Loan @21
//~ ERROR R-Loan @22
//~ UNCHECKED outcome
struct W: forget { a: Int, b: Int }
enum O: forget { Has(W), Ref2(&Int), No }
effect Ef { tail op get() -> Int; tail op set(n: Int) -> Unit; tail op take(p: &Int) -> Int; tail op run(f: fn() -> Int) -> Int;}
handler Hb(mut p: &mut W, mut k: Int) for Ef { tail get() { 0} tail set(n: Int) {} tail take(p: &Int) { 0} tail run(f: fn() -> Int) { 0} }
handler Catch for Throw { raise throw(m: Str) { 0} }
fn wa(x: &mut W) -> Unit { x.a = 5;}
fn ra(x: &W) -> &Int { &x.a }
fn inc(x: &mut Int) -> Int { 0}
fn may[t: Throw](k: Int) -> Int { if k < 3 { t.throw("no") } else { 0} }
fn main() -> Int {
    let v1 = W { a: 1, b: 2 };
    let v2 = W { a: 3, b: 4 };
    let s = 0;
    let v3 = Ref2(ra(&v1));
    let v11 = &mut v1;
    match &mut v3 { Has(v12) => { s = s +% with c17 = Catch {  may[c17]( 0)  on_abort { wa(&mut v1);} };}, Ref2(u12) => {}, No => () };
    s = s +% with c20 = Catch  {  may[c20]( 0) } on_abort { v1.b = inc(&mut v2.b); s = s +% with h21 = Hb(&mut *v11, 1) { 0};} ;
    let v22 = Ref2(&(*v11).a); 0}

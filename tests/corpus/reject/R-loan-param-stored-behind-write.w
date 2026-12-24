// corpus.md §5.S.4 R-loan-param-stored-behind-write ❌ R-Loan: a callee stores in `*p` a shared borrow of `*t`, both `&mut` parameters, and a write to `*t` follows (R-Loan clause 15)
//~ ERROR R-Loan @11
// What `*t` may borrow has a stand-in that holds the loan `*p` keeps of `*t`, so the write counted as made through it and spared it. Reached only through the storage written, it is another holder's (decision 15833). Accepted at 17c1399a7.
//~ UNCHECKED violation frozen-referent
struct Tok: forget { x: Int }
struct Bor: forget { g: &Tok }
struct P: forget { f: &Bor }
fn touch(p: &mut P, a: &mut Bor) -> Unit { (*p).f = &*a; }
fn go(p: &mut P, t: &mut Bor, c: &Tok) -> Int {
    touch(p, &mut *t);
    *t = Bor { g: c };
    (*(*p).f).g.x
}
fn main() -> Int {
    let a = Tok { x: 7 }; let c = Tok { x: 5 };
    let z = Bor { g: &a }; let t = Bor { g: &a };
    let p = P { f: &z };
    go(&mut p, &mut t, &c)
}

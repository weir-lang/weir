// corpus.md §5.D.1 R-loan-op-runs-a-closure-on-what-its-captures-are-by-then ❌ R-Loan: `r` is made a borrow of `b` after the closure was written that hands on `&mut *r` and `&b`, and the op runs it then
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
effect T { tail op t(f: fn() -> Int) -> Int; }
handler TH for T { tail t(f: fn() -> Int) { f() } }
fn two(m: &mut Int, s: &Int) -> Int { let v = *s; *m = 5; v +% *s }
fn main() -> Int {
    let a = 1;
    let b = 2;
    let r = &mut a;
    let f = || -> Int { two(&mut *r, &b) };
    r = &mut b;
    with t = TH { t.t(f) }
}

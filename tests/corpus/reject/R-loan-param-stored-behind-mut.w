// corpus.md §5.S.4 R-loan-param-stored-behind-mut ❌ R-Loan: as R-loan-param-stored-behind-write, the borrow stored one of what an `&mut` in `*t` points to and the write made through that `&mut`
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
struct M: forget { m: &mut Int }
struct P: forget { f: &Int }
fn touch(p: &mut P, a: &mut M) -> Unit { (*p).f = &*(*a).m; }
fn go(p: &mut P, t: &mut M) -> Int { touch(p, &mut *t);
    *t.m = 5;
    *p.f }
fn main() -> Int {
    let z = 7; let u = 4;
    let t = M { m: &mut u };
    let p = P { f: &z };
    go(&mut p, &mut t)
}

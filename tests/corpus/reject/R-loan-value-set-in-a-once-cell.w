// corpus.md §5.D.1 R-loan-value-set-in-a-once-cell ❌ R-Loan: the cell keeps the borrow that `try_set` was handed, of `o` through `s.w`, which the write to `*s.w` ends
//~ ERROR R-Loan @14
//~ UNCHECKED violation frozen-referent
use std::cell::{OnceCell, OnceCell::new as once_new, OnceCell::try_set as once_try_set, OnceCell::get as once_get};
struct S: forget { p: &Int, w: &mut Int }
fn get(x: &&mut Int) -> &Int { &**x }
fn main[a: Alloc, f: Free]() -> Int {
    let o = 41;
    let z = 0;
    let s = S { p: &z, w: &mut o };
    let c = once_new<&Int>[a]();
    let t = match once_try_set<&Int>(&c, get(&s.w)) { Ok(_) => 0, Err(v) => 1 };
    *s.w = 5;
    let v = match once_get<&Int>(&c) { Some(x) => **x, None => 100 };
    destroy[f] c;
    v
}

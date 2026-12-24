// corpus.md §5.K.34 R-closure-repoint-struct-param ❌ R-Loan: as R-closure-repoint-struct, re-pointed into a parameter's referent
//~ ERROR R-Loan @12
// No loan stands for a parameter's referent; the write lands there at a path no loan knows.
//~ UNCHECKED violation frozen-referent
struct B: forget { len: Int, q: Int }
struct N: forget { k: Int, i: B }
struct M: forget { m: &mut B, k: Int }
fn ap(f: fn() -> Int) -> Int { f() }
fn go(n: &mut N) -> Int {
    let a = B { len: 1, q: 0 };
    let rs = M { m: &mut a, k: 0 };
    let f = || -> Int { let s = &(*n).i.len; (*rs.m).len = 5; *s };
    rs.m = &mut (*n).i;
    ap(f)
}
fn main() -> Int { let n = N { k: 0, i: B { len: 2, q: 0 } }; go(&mut n) }

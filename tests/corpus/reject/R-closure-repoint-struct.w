// corpus.md §5.K.34 R-closure-repoint-struct ❌ R-Loan: the capture is a struct holding the `&mut`, re-pointed to `n.i`
//~ ERROR R-Loan @13
// A captured holder depends on itself; what it holds is its own loan, not one held behind it (W-ClosureBorrow clause 7).
//~ UNCHECKED violation frozen-referent
struct B: forget { len: Int, q: Int }
struct N: forget { k: Int, i: B }
struct M: forget { m: &mut B, k: Int }
fn ap(f: fn() -> Int) -> Int { f() }
fn main() -> Int {
    let n = N { k: 0, i: B { len: 2, q: 0 } };
    let a = B { len: 1, q: 0 };
    let rs = M { m: &mut a, k: 0 };
    let f = || -> Int { let s = &n.i.len; (*rs.m).len = 5; *s };
    rs.m = &mut n.i;
    ap(f)
}

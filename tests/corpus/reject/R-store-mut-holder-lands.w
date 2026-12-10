// corpus.md §5.K.184 R-store-mut-holder-lands ❌ R-Loan: a callee handed `&mut s`, `s` an `&mut d`, stores `&c.n` through it into `d`, which still holds it after `&mut c`
// `put`'s write-back lands in `s` and past it where a write through `s` would (`store_reach`, R-Store clauses 1 and 4): `s` is an `&mut D`, so `d` gains the loan `&c.n`, which `&mut c` ends while `d` holds it, and `*d.r` reads it (R-Loan). Unchecked, the read sees `c.n` after the write `q.n = 3` the shared borrow froze. A-store-shared-holder-call is the same store through a shared borrow, which lands in `s` alone (decision 12625).
//~ ERROR R-Loan @17
//~ UNCHECKED violation frozen-referent
struct C: forget { p: &Int, n: Int }
struct D: forget { r: &Int }
fn put(x: &mut &mut D, y: &Int) -> Unit { (**x).r = y; }
fn main() -> Int {
    let a = 1;
    let b = 0;
    let c = C { p: &a, n: 2 };
    let d = D { r: &b };
    let s = &mut d;
    put(&mut s, &c.n);
    let q = &mut c;
    q.n = 3;
    *d.r
}

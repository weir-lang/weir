// corpus.md §5.S.3 A-loan-value-by-value-beside-a-shared-loan ✅ R-Loan: a value made from the `&mut` of `s` is handed on by value: what only the shared borrow `s` holds beside it lends is not written, so that borrow lives on (value 9)
//~ OUTCOME value 9
struct P: forget { x: Int, y: Int }
struct D: forget { u: &mut Int, v: &mut Int }
struct K: forget { p: &Int, w: &mut P }
fn ud(d: D) -> Int { *d.u = 5; *d.v = 6; *d.u }
fn dv(x: &mut P) -> D { D { u: &mut x.x, v: &mut x.y } }
fn main() -> Int { let a = P { x: 1, y: 2 }; let k = 4; let s = K { p: &k, w: &mut a }; let n = ud(dv(s.w)); let m = ud(dv(s.w)); *s.p +% m }

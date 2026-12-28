// corpus.md §5.S.2 R-escape-self-reborrow-reached-only ❌ R-Loan clause 32: `s.p = &(*(*s.w).w).x`, a borrow taken two `&mut`s down through `s.w`, which `s` holds beside it
// Runs clean here (value 46), and Rust accepts it: refused where it is stored, as no use of `s` whole could follow (decision 16910). `let p = &(*(*s.w).w).x` keeps the two apart.
//~ ERROR R-Loan @13
//~ UNCHECKED outcome
struct Pt: forget copy { x: Int, y: Int }
struct T: forget { w: &mut Pt }
struct S: forget { p: &Int, w: &mut T }
fn take_t(v: T) -> Int { (*v.w).x = 5; (*v.w).x }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let z = 0;
    let t = T { w: &mut o };
    let k = { let s = S { p: &z, w: &mut t }; s.p = &(*(*s.w).w).x; *s.p };
    k +% take_t(t)
}

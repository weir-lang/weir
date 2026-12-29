// corpus.md §5.S.2 R-escape-self-reborrow-behind ❌ R-Loan: `(*s.t).p = &(*(*s.t).w).x` stores, behind `s.t`, into `t` a borrow taken through `t`'s own `&mut`, and `take(t)` hands `t` whole to code that writes through `t.w` and reads `*t.p` (decision 13430)
// The store lands past a dereference, in what `s`'s borrows reach, so `t`, which the value depends on, keeps itself among what it holds and depends on itself (R-Store clause 1, R-Escape clause 4). Rust refuses the move (E0505). Unchecked, frozen-referent reports the read. Since decision 16910 the store itself is refused (R-Loan clause 32).
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
struct Pt: forget copy { x: Int, y: Int }
struct T: forget { p: &Int, w: &mut Pt }
struct S: forget { t: &mut T }
fn take(v: T) -> Int { (*v.w).x = 5; *v.p }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let z = 0;
    let t = T { p: &z, w: &mut o };
    { let s = S { t: &mut t }; (*s.t).p = &(*(*s.t).w).x; };
    take(t)
}

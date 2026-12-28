// corpus.md §5.S.2 R-escape-self-reborrow-handed ❌ R-Loan: `s.p = &(*s.w).x` stores into `s` a borrow taken through its own `&mut`, and `take(s)` hands the pair whole to code that writes through one and reads the other (decision 13430)
// The store keeps `s` among what `s` holds, since the value depends on `s` (R-Store clause 1), so `s` depends on itself (R-Escape clause 4): the argument depends on `s`, moved by that use, and holds the shared loan its own writer ends (R-Loan clause 15). Base dropped `s` from what it held, so `take` wrote `o.x` under the read of `*v.p`. Rust refuses the move (E0505). Unchecked, frozen-referent reports the read. Since decision 16910 the store itself is refused (R-Loan clause 32).
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
struct Pt: forget copy { x: Int, y: Int }
struct S: forget { p: &Int, w: &mut Pt }
fn take(v: S) -> Int { (*v.w).x = 5; *v.p }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let z = 0;
    let s = S { p: &z, w: &mut o };
    s.p = &(*s.w).x;
    take(s)
}

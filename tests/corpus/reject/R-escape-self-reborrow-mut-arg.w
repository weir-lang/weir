// corpus.md §5.S.2 R-escape-self-reborrow-mut-arg ❌ R-Loan: `s.p = &(*s.w).x`, then `take(&mut s)` writes `o.x` through `(*v).w` and reads `*(*v).p` (decision 13430)
// `take` receives `(*v).w` and `(*v).p` as distinct storage, so its write behind `&mut s` ends the loan only `s` holds, and the argument holds it ended (R-Loan clause 15). Base kept every loan an operand held behind its `&mut` for the handing check, which compares only operands. Rust refuses the borrow (E0502). Unchecked, frozen-referent reports the read. Since decision 16910 the store itself is refused (R-Loan clause 32).
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
struct Pt: forget copy { x: Int, y: Int }
struct S: forget { p: &Int, w: &mut Pt }
fn take(v: &mut S) -> Int { (*(*v).w).x = 5; *(*v).p }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let z = 0;
    let s = S { p: &z, w: &mut o };
    s.p = &(*s.w).x;
    take(&mut s)
}

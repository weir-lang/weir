// corpus.md §5.S.2 R-escape-self-reborrow-shape ❌ R-Loan: `s.p` borrows into the payload of `*s.w` through `s.w`, and `take(s)` hands the pair to code that writes `Empty` through `s.w` and reads `*s.p` (decision 13430)
// As R-escape-self-reborrow-handed, with an enum payload: `s` depends on itself (R-Escape clause 4), so the argument depends on `s`, moved by that use, and holds the loan its own writer ends (R-Loan clause 15). Base refused it only by R-Escape on the variant node, and only because no local counted as its own writer (decision 13391). Rust refuses the move (E0505). Unchecked, shape reports the read. Since decision 16910 the store itself is refused (R-Loan clause 32).
//~ ERROR R-Loan @12
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
struct S: forget { p: &Int, w: &mut Opt }
fn take(v: S) -> Int { *v.w = Empty; *v.p }
fn main() -> Int {
    let o = Full(41);
    let z = 0;
    let s = S { p: &z, w: &mut o };
    s.p = match &*s.w { Full(q) => q, Empty => &z };
    take(s)
}

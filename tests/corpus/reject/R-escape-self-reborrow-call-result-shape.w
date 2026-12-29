// corpus.md §5.S.2 R-escape-self-reborrow-call-result-shape ❌ R-Loan: R-escape-self-reborrow-call-result with an enum payload: `s.p = get(&s.w, &z)` borrows into `*s.w`'s variant, and `take(s)` writes `Empty` through `s.w` before reading `*s.p` (decision 13430)
// `s` depends on itself (R-Escape clause 4), so the argument is refused whether or not the variant node it borrows into is kept across the hand-over (decision 13091's narrowing). Rust refuses the move (E0505). As there, `s` keeps the shared loan `&s.w` the handing ends: R-Loan at the same use (decision 15420). Unchecked, shape reports the read. Since decision 16910 the store itself is refused (R-Loan clause 32).
//~ ERROR R-Loan @13
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
struct S: forget { p: &Int, w: &mut Opt }
fn get(x: &&mut Opt, d: &Int) -> &Int { match &**x { Full(q) => q, Empty => d } }
fn take(v: S) -> Int { *v.w = Empty; *v.p }
fn main() -> Int {
    let o = Full(41);
    let z = 0;
    let s = S { p: &z, w: &mut o };
    s.p = get(&s.w, &z);
    take(s)
}

// corpus.md §5.S.2 R-escape-self-reborrow-call-result ❌ R-Loan: `s.p = get(&s.w)` stores into `s` a call's result that reaches what `s.w` points to through a shared borrow of `s.w`, and `take(s)` hands the pair to code that writes through `s.w` and reads `*s.p` (decision 13430)
// The result holds no loan taken through `&mut o`, but it depends on `s`, the root of `&s.w`, so the store keeps `s` among what `s` holds and `s` depends on itself (R-Store clause 1, R-Escape clause 4): the argument depends on `s`, moved by that use. Base accepted it (decision 13480's H3). Rust refuses the move (E0505). Since decision 15420 `s` also keeps the shared loan `&s.w`, which lends what `s.w` points to, so handing `s` to a writer of it ends that loan: R-Loan at the same use, as the R-Loan text reads it (backlog L60 item 4). Unchecked, frozen-referent reports the read. Since decision 16910 the store itself is refused (R-Loan clause 32).
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
struct S: forget { p: &Int, w: &mut Int }
fn get(x: &&mut Int) -> &Int { &**x }
fn take(v: S) -> Int { *v.w = 5; *v.p }
fn main() -> Int {
    let o = 41;
    let z = 0;
    let s = S { p: &z, w: &mut o };
    s.p = get(&s.w);
    take(s)
}

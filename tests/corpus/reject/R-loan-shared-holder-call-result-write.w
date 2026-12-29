// corpus.md §5.S.4 R-loan-shared-holder-call-result-write ❌ R-Loan: `s.p = get(&s.w, &z)` stores a borrow of what `s.w` points to, reached through a shared borrow of the slot; `*s.w = 5` writes it and `*s.p` reads it (R-Loan clause 14: a shared loan of a place lends what the `&mut`s held there point to; decision 15420)
// Accepted at e1503919f (frozen-referent; backlog L60 item 1, found by review): the call's result lent the slot `s.w` and nothing behind it, and the store into `s`, whose type holds no borrow of an `S`, dropped that loan, so the write ended nothing `s` held. The shared loan now keeps the storage behind its `&mut`s as its `behind`, never its place: `s` keeps the loan, which the write ends. Rust refuses its twin (E0506). Since decision 16910 the store itself is refused (R-Loan clause 32).
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct S: forget { p: &Int, w: &mut Int }
fn get(x: &&mut Int, d: &Int) -> &Int { &**x }
fn main() -> Int {
    let o = 41;
    let z = 0;
    let s = S { p: &z, w: &mut o };
    s.p = get(&s.w, &z);
    *s.w = 5;
    *s.p
}

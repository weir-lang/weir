// corpus.md §5.K.207 R-loan-self-tied-copy ❌ R-Loan, R-Escape: a copy of a struct that holds an `&mut` and a borrow of what that leads to is handed on
// `take(s)` writes through `v.w`, which ends what `v.p` borrows (decision 16716).
//~ ERROR R-Escape @14
//~ ERROR R-Loan @14
//~ UNCHECKED violation shape
enum Opt: forget { Full(Int), Empty }
struct S: forget copy { p: &Int, w: &mut Opt }
fn take(v: S) -> Int { *v.w = Empty; *v.p }
fn main() -> Int {
    let o = Full(41);
    let z = 0;
    let s = S { p: &z, w: &mut o };
    s.p = match &*s.w { Full(q) => q, Empty => &z };
    take(s)
}

// corpus.md §5.S.2 A-escape-self-reborrow-local ✅ value 41: R-escape-self-reborrow-handed's neighbour, the borrow through `s.w` held in a local, read, and never stored into `s` before `s` is handed (decision 13430)
// `q` depends on `s`, but `s` does not: handing `s` ends `q`'s loan, dead by then (R-Loan clause 14). Rust accepts it.
//~ OUTCOME value 41
struct Pt: forget copy { x: Int, y: Int }
struct S: forget { p: &Int, w: &mut Pt }
fn take(v: S) -> Int { (*v.w).x = 5; *v.p }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let z = 0;
    let s = S { p: &z, w: &mut o };
    let q = &(*s.w).x;
    let k = *q;
    take(s) +% k
}

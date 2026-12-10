// corpus.md §5.K.6 R-shared-borrow-write-forms ❌ W-Type
// Each write form is rejected on storage behind `&`: an `&mut` borrow, a `match &mut`, and an assignment in a closure through its `&S` parameter (decision 301).
//~ ERROR W-Type @9
//~ ERROR W-Type @10
//~ ERROR W-Type @13
enum Opt: forget copy { Full(Int), Empty }
struct S: forget { n: Int, o: Opt }
fn bump(s: &S) -> Int {
    let m = &mut s.n;
    match &mut s.o { Full(p) => *p, Empty => *m }
}
fn set(s: S) -> Int {
    let f = |p: &S| -> Unit { p.n = 2 };
    f(&s);
    s.n
}
fn main() -> Int {
    let s = S { n: 1, o: Empty };
    bump(&s) +% set(s)
}

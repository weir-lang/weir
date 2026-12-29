// corpus.md §5.K.208 R-loan-result-of-the-same-borrow-re-assigned ❌ R-Loan: `r = ids(r)` may hold what `r` held, and `fS` replaces the box that `q` borrows through it
// Found by breaking the self-hosted check: without what `may_store` (into.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ ERROR R-Loan @19
//~ UNCHECKED violation object-liveness
struct S: destruct {
    p: &Int,
    w: &mut Box[home] Int,}
fn ids(a: &mut S) -> &mut S { a }
fn fS[Alloc: Alloc](s: &mut S) -> Unit {
    let __t1 = new[Alloc] (9);
    let __old2 = replace(&mut *s.w, __t1);
    destroy __old2
}
fn g[Alloc: Alloc](h: S) -> Int {
    let r = &mut h;
    r = ids(r);
    let q = &**r.w;
    fS[Alloc](r);
    *q
}
fn main[Alloc: Alloc]() -> Int {
    let x = new[Alloc] (1);
    let __t1 = g[Alloc](S { p: &0, w: &mut x });
    destroy x;
    __t1
}
pub fn Buf__std__buf__truncate<T: drops {Free}
, r: region>[Free: Free]() -> Unit {}
pub fn Buf__std__buf__clear<T: drops {Free}
, r: region>[Free: Free]() -> Unit {}

// corpus.md §5.S.2 A-escape-self-reborrow-other-mut ✅ value 41: R-escape-self-reborrow-handed's neighbour, the stored borrow taken through another local's `&mut` before the store, `s.w` pointing elsewhere (decision 13430)
// `&(*r).x` depends on `r`, not on `s`, so `s` holds no borrow of itself, and `take` writes `o2` beside a borrow of `o`. Rust accepts it.
//~ OUTCOME value 41
struct Pt: forget copy { x: Int, y: Int }
struct S: forget { p: &Int, w: &mut Pt }
fn take(v: S) -> Int { (*v.w).x = 5; *v.p }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let o2 = Pt { x: 1, y: 0 };
    let z = 0;
    let r = &mut o;
    let s = S { p: &z, w: &mut o2 };
    s.p = &(*r).x;
    take(s)
}

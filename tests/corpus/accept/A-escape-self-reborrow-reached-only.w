// corpus.md §5.S.2 A-escape-self-reborrow-reached-only ✅ value 46: R-escape-self-reborrow-behind's neighbour, `s.p = &(*(*s.w).w).x` stored into `s` alone, `t` behind `s.w` only reached, then `t` handed on after `s`'s block (decision 13430)
// A path of fields of `s`, no borrow, lands in `s` alone, so only `s` depends on itself and `t`, which holds no borrow of itself, moves freely once `s` is gone. Rust accepts it.
//~ OUTCOME value 46
struct Pt: forget copy { x: Int, y: Int }
struct T: forget { w: &mut Pt }
struct S: forget { p: &Int, w: &mut T }
fn take_t(v: T) -> Int { (*v.w).x = 5; (*v.w).x }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let z = 0;
    let t = T { w: &mut o };
    let k = { let s = S { p: &z, w: &mut t }; s.p = &(*(*s.w).w).x; *s.p };
    k +% take_t(t)
}

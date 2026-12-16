// corpus.md §5.V R-generic-call-drops-forward ❌ R-TypeBound, R-DropRow
// Forwarding an abstract `T: drops {lg}` or a `Box[_] P` in a region without an owner in scope to a callee whose type parameter lacks the required `drops` capability is rejected (R-TypeBound when the callee's `drops` bound is empty, R-DropRow when non-empty; ambient monitor); supplying a `Free` capability for a different region is also rejected. `Pair<T, …>` with `T: drops {lg}` is admitted: forming it checks no drop row, and `destroy[lg] p` supplies `lg` (decision 642).
//~ ERROR R-TypeBound @22
//~ ERROR R-DropRow @25
//~ ERROR R-TypeBound @28
//~ ERROR R-DropRow @31
//~ ERROR R-DropRow @35
// `bad_destroy_wrong_free`'s `Pair<T, Int>` is no longer R-DropRow: a type is formed against no `drops` bound (decision 642).
//~ UNCHECKED violation ambient
use std::alloc::{bump_alloc};
effect Lg { tail op log(m: Str) -> Unit; }
effect Fs { tail op close(n: Int) -> Unit; }
handler HLg for Lg { tail log(m: Str) { event(m) } }
handler Pool(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
struct P: forget { x: Int }
struct G: destruct { m: Str } drop[l: Lg] { l.log(self.m) }
struct Pair<A, B>: destruct { r: Box[home] P, a: A, b: B }
fn drop_empty_t<U>(x: U) -> Unit { destroy x }
fn drop_fs_t<U: drops {fs}>[fs: Fs](x: U) -> Unit { destroy[fs] x }
fn drop_free_t<U: drops {f}>[f: Free](x: U) -> Unit { destroy[f] x }
fn fwd_empty<T: drops {lg}>[lg: Lg](x: T) -> Unit {
    drop_empty_t<T>(x)
}
fn fwd_wrong<T: drops {lg}>[lg: Lg, fs: Fs](x: T) -> Unit {
    drop_fs_t<T>[fs](x)
}
fn fwd_box_empty(b: Box[_] P) -> Unit {
    drop_empty_t<Box[_] P>(b)
}
fn fwd_box_wrong[fs: Fs](b: Box[_] P) -> Unit {
    drop_fs_t<Box[_] P>[fs](b)
}
fn fwd_box_wrong_reg[alloc: Alloc](b: Box[_] P) -> Unit {
    let ar = arena[alloc]();
    drop_free_t<Box[_] P>[ar.free](b)
}
fn bad_destroy_box<T: drops {lg}, U: drops {f}>[lg: Lg, f: Free, a: Alloc {alloc: tail}](x: T, y: U) -> Unit {
    let rp = new[a] P { x: 1 };
    let b = new[a] P { x: 2 };
    let p = Pair<T, Box[_] P> { r: rp, a: x, b: b };
    destroy[lg] p;
    destroy[f] y
}
fn bad_destroy_wrong_free<T: drops {lg, fa}>[lg: Lg, fa: Free](x: T) -> Unit {
    let pool_buf = array_repeat(0u8, 4096); with pool = Pool(array_view_mut(&mut pool_buf), 0usize) {
        let rp = new[pool] P { x: 1 };
        let rp2 = new[pool] P { x: 1 };
        let b = new[pool] P { x: 2 };
        let p = Pair<T, Int> { r: rp, a: x, b: 0 };
        destroy[lg, fa] p;
        let p2 = Pair<Int, Box[pool] P> { r: rp2, a: 0, b: b };
        destroy p2
    }
}
fn main() -> Unit {
    with lg = HLg { fwd_empty<G>[lg](G { m: "hi" }) }
}

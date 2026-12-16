// corpus.md §5.V R-generic-struct-drops-bound ❌ R-Linear
// A generic struct's kinds follow its arguments: a linear struct holding a linear field is `linear` (`Index::destr_in`), and a destruct struct without glue holding a linear argument is linear too. Forming `Plain<G>`, `WithLg<F>` or `Homed<Box[_] P>` checks no drop row since decision 642 (their destroys here supply what the rows need); this case once reported R-TypeBound and R-DropRow at each.
//~ ERROR R-Linear @48
//~ ERROR R-Linear @51
use std::alloc::{bump_alloc};
effect Lg { tail op log(m: Str) -> Unit; }
effect Fs { tail op close(n: Int) -> Unit; }
handler Pool(mut buf: &mut Slice u8, mut used: usize) for Alloc { fallible alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
handler PoolFree[a: Alloc] for Free region a { tail free(p: Mem[_]) { discard p } }
struct P: forget { x: Int }
struct G: destruct { m: Str } drop[l: Lg] { l.log(self.m) }
struct F: destruct { n: Int } drop[f: Fs] { f.close(self.n) }
struct Tok: linear { n: Int }
struct Plain<T>: destruct { v: T }
struct WithLg<T>: destruct { v: T }
struct Homed<T>: destruct { r: Ref[home] P, v: T }
struct BadHomedNested<T>: destruct { r: Ref[home] P, p: Plain<T> }
struct LinOuter<T>: linear { v: Option<Tok>, x: T }
struct DestrNoDrop<T: linear>: destruct { v: T }
fn bad_param<T: drops {lg}>[lg: Lg](x: T) -> Unit {
    let p = Plain<T> { v: x };
    destroy[lg] p
}
fn bad_atom[l: Lg {log: tail}](g: G) -> Unit {
    let p = Plain<G> { v: g };
    destroy p
}
fn bad_other_atom[f: Fs {close: tail}](x: F) -> Unit {
    let p = WithLg<F> { v: x };
    destroy p
}
fn bad_free[a: Alloc {alloc: tail}, f: Free {free: tail}]() -> Unit {
    let b = new[a] P { x: 1 };
    let p = Plain<Box[_] P> { v: b };
    destroy p
}
fn bad_homed_free[a: Alloc {alloc: tail}, alloc: Alloc](rp: Ref[_] P) -> Unit {
    let ar = arena[alloc]();
    let r = alloc_ref(ar, P { x: 1 });
    let b_ok = new[a] P { x: 1 };
    let h_ok = Homed<Box[_] P> { r: rp, v: b_ok };
    destroy h_ok;
    let b = new[a] P { x: 2 };
    let h = Homed<Box[_] P> { r: r, v: b };
    destroy h
}
fn bad_lin_outer(x: LinOuter<Int>) -> Unit {
    destroy x
}
fn bad_destr_no_drop(x: DestrNoDrop<Tok>) -> Unit {
    destroy x
}
fn main() -> Unit { () }

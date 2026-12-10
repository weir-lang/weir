// corpus.md §5.V A-generic-structural-kinds ✅ R-Linear
// Positive counterparts to `R-generic-structural-kinds`: `discard` of a linear struct holding `T: copy` succeeds (`discard_abandons` is false when `T: copy`), a `copy` struct/enum with `T: copy` is copyable (`is_copy_in`), a movable struct/enum with movable `T` moves (`is_fix_in`), a clause returning `Wrap<T: forget>` is not rejected by `owned_out` (`owns_cont_in` is false when `T: forget`), and a boxed struct/enum destructor resolves nested glue through `Box` (`top_drop_in`, `nested_glue_in`).
//~ OUTCOME value 14
//~ TRACE top, inner
effect Lg { tail op log(m: Str) -> Unit; }
handler HLg for Lg { tail log(m: Str) { event(m) } }
struct LinCopy<T: copy>: linear { v: T }
struct CopyHold<T: copy>: forget copy { a: T, b: T }
enum CopyEnum<T: copy>: forget copy { One(T, T), Two(Int) }
struct MovWrap<T: fix>: forget { v: T }
enum MovEnum<T: fix>: forget { V(T), E }
struct ForgetHold<T: forget>: forget { v: T }
effect Get<T: forget> { once op get() -> ForgetHold<T>; }
handler HGet<T: forget copy>(d: T) for Get<T> {
    once get() cont k {
        cancel k;
        ForgetHold<T> { v: self.d }
    }
}
struct Inner: destruct { x: Int } drop { event("inner") }
struct Outer<T>: destruct { v: T } drop[l: Lg] { l.log("top") }
fn ok_discard<T: copy>(x: LinCopy<T>) -> Unit {
    discard x
}
fn ok_copy<T: copy>(s: CopyHold<T>, e: CopyEnum<T>) -> CopyHold<T> {
    let s1 = s;
    let s2 = s;
    let e1 = e;
    let e2 = e;
    s2
}
fn ok_mov<T: copy>(s: MovWrap<T>, e: MovEnum<T>) -> MovWrap<T> {
    let s1 = s;
    let e1 = e;
    s1
}
fn main[alloc: Alloc]() -> Int {
    ok_discard<Int>(LinCopy<Int> { v: 1 });
    let ch = ok_copy<Int>(CopyHold<Int> { a: 7, b: 7 }, One<Int>(1, 2));
    let mw = ok_mov<Int>(MovWrap<Int> { v: ch.a +% ch.b }, V<Int>(3));
    let fh = with g = HGet<Int>(mw.v) { g.get() };
    let a = arena[alloc]();
    with l = HLg {
        let b = with a { new[a.alloc] Outer<Inner> { v: Inner { x: 1 } } };
        destroy[l] b
    };
    fh.v
}

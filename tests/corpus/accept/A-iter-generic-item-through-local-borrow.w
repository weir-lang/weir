// corpus.md §5.W.17 A-iter-generic-item-through-local-borrow ✅ R-HandOut clause 7: a generic clause hands out a copy of a `T` field read through the element borrow it took itself, `let p = buf_ref(__self.b, i)`; the item borrows what the element holds, never the element (decision 4463)
// As A-iter-generic-item-from-source, over a `Buf` of `copy` structs: `next` borrows element `i` into the clause-local `p` and hands out `p.x`, a `T` read out of storage, by parametricity one the clause was given, so none of the body's own nodes (`p`, the element it borrows) is among what the op result is judged by. Before, the copy carried the element node, which ends with the clause: R-HandOut and R-ShapeStable. `*r` reads `m`: 4 + 3, value 7.
//~ OUTCOME value 7
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref as buf_ref};
effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T>; }
struct P<T: copy>: forget copy { x: T }
struct It<T: copy>: forget { b: &Buf<P<T>>, i: usize }
handler Iter__It<T: copy> for Iter<It<T>, T> {
    tail next(__self: &mut It<T>) {
        if __self.i < __self.b.len {
            let p = buf_ref<P<T>>(__self.b, __self.i);
            __self.i = __self.i +% 1usize;
            Some<T>(p.x)
        } else { None<T>() }
    }
}
canon<T: copy> Iter<It<T>, T> = Iter__It<T>;
fn last<I, T: copy>[it: Iter<I, T> row {diverge}](i: I, d: T) -> T {
    let j = i;
    let r = d;
    loop { match it.next(&mut j) { Some(x) => { r = x }, None => { destroy j; return r } } }
}
fn main[a: Alloc, f: Free]() -> Int {
    let k = 3;
    let m = 4;
    let z = 0;
    let b = buf_new<P<&Int>>[a]();
    buf_push<P<&Int>>[a](&mut b, P<&Int> { x: &k });
    buf_push<P<&Int>>[a](&mut b, P<&Int> { x: &m });
    let r = with it = canon Iter<It<&Int>, &Int> { last<It<&Int>, &Int>[it](It<&Int> { b: &b, i: 0usize }, &z) };
    let v = *r +% k;
    destroy[f] b;
    v
}

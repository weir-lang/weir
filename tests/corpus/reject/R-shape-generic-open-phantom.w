// corpus.md §5.T R-shape-generic-open-phantom ❌ R-Escape, R-ShapeStable: R-ShapeStable clause 12, a type parameter not closed may be any type even where no field stores it, so a `Tag<U>` may be a `Tag<T>` or a `Tag<Int>`; the list's cell keeps its `&` from freezing it (clause 4)
// `U` is not `owned`, so it is not closed: `Tag<U>` stores no `U`, yet it may be the `Tag<T>` (`next`, `T` closed), the `Tag<Int>` (`next_int`) and, through `W<U>`'s field `u`, store anything (`next_w`): each write retires the item it borrowed, as A-shape-generic-iter-position-write's `owned` form does not (clauses 10, 11; decision 10130).
//~ ERROR R-Escape @20
//~ ERROR R-ShapeStable @22
//~ ERROR R-Escape @30
//~ ERROR R-ShapeStable @32
//~ ERROR R-Escape @40
//~ ERROR R-ShapeStable @42
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref as buf_ref};
struct Tag<T>: forget { k: Int }
struct List<T>: destruct { vals: Buf<T>, hits: Atomic[u64] }
struct Iter<T, U: forget copy>: forget { list: &List<T>, at: Option<Tag<U>>, w: W<U>, i: usize }
struct W<U: forget copy>: forget { u: U, o: Option<Int> }
fn next<T: owned, U: forget copy>(it: &mut Iter<Tag<T>, U>) -> Option<&Tag<T>> {
    let l = it.list;
    let i = it.i;
    if i < l.vals.len {
        let v = buf_ref<Tag<T>>(&l.vals, i);
        it.at = Some<Tag<U>>(Tag<U> { k: 1 });
        return Some<&Tag<T>>(v)
    } else { () };
    None<&Tag<T>>()
}
fn next_int<U: forget copy>(it: &mut Iter<Tag<Int>, U>) -> Option<&Tag<Int>> {
    let l = it.list;
    let i = it.i;
    if i < l.vals.len {
        let v = buf_ref<Tag<Int>>(&l.vals, i);
        it.at = Some<Tag<U>>(Tag<U> { k: 1 });
        return Some<&Tag<Int>>(v)
    } else { () };
    None<&Tag<Int>>()
}
fn next_w<U: forget copy>(it: &mut Iter<Tag<Int>, U>, u: U) -> Option<&Tag<Int>> {
    let l = it.list;
    let i = it.i;
    if i < l.vals.len {
        let v = buf_ref<Tag<Int>>(&l.vals, i);
        it.w = W<U> { u: u, o: None<Int>() };
        return Some<&Tag<Int>>(v)
    } else { () };
    None<&Tag<Int>>()
}
fn main() -> Int { 0 }

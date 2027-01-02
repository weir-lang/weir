// corpus.md §5.T R-shape-canon-other-param-in-unit ❌ R-Escape, R-ShapeStable: R-ShapeStable clause 12, `K: canon(KRef2<U>)` lending its `&U` argument opens `U`, so `next`'s write of `it.at: Option<U>` may move what an `&T` item borrows inside a `U`, the list's cell keeping its `&` from freezing it (clause 4); the cost of decision 13050's rule, noted at the loss naming `K`'s bound
// A-shape-generic-two-closed-params with `next` also handed `kk: &K` (review ReviewCanon pr2): the run is clean, and the base accepted it; with `K`'s op lending only its receiver, or unlent, `U` stays closed and it is accepted. The note is pinned in tests/cli.rs.
//~ ERROR R-Escape @22
//~ ERROR R-ShapeStable @24
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref as buf_ref};
struct Kz: forget { z: Int }
effect KRef2<Self_, A> { tail op k_ref(__self: &Self_, a: &A) -> &{a} Int; }
handler KRefKz for KRef2<Kz, Int> shared { tail k_ref(__self: &Kz, a: &Int) { a } }
canon KRef2<Kz, Int> = KRefKz;
effect KS<Self_> { tail op ks(__self: &Self_) -> Int; }
handler KSInt for KS<Int> shared { tail ks(__self: &Int) { *__self } }
canon KS<Int> = KSInt;
struct List<T>: destruct { vals: Buf<T>, hits: Atomic[u64] }
struct Iter<T, U: forget copy>: forget { list: &List<T>, at: Option<U>, i: usize }
fn next<T: owned, U: forget copy owned, K: canon(KRef2<U>)>(kk: &K, it: &mut Iter<T, U>, u: U) -> Option<&T> {
    let l = it.list;
    let i = it.i;
    if i < l.vals.len {
        let v = buf_ref<T>(&l.vals, i);
        it.at = Some<U>(u);
        it.i = i +% 1usize;
        return Some<&T>(v)
    } else { () };
    None<&T>()
}
fn main[a: Alloc, f: Free]() -> Int {
    let l = List<Int> { vals: buf_new<Int>[a](), hits: atomic(0u64) };
    buf_push<Int>[a](&mut l.vals, 5);
    buf_push<Int>[a](&mut l.vals, 7);
    let it = Iter<Int, Int> { list: &l, at: None<Int>(), i: 0usize };
    let t = 0;
    let kz = Kz { z: 0 };
    loop {
        match next<Int, Int, Kz>(&kz, &mut it, 1) {
            Some(x) => { t = t +% *x },
            None => { break },
        }
    };
    destroy[f] l;
    t
}

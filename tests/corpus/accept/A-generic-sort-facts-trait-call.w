// corpus.md §5.W.17 A-generic-sort-facts-trait-call ✅ R-OverflowFact × R-EntryFact: the proved element reads of a generic `is_sorted` after a trait op handed `&T` (decisions 830, 835; formerly R-EntryFact, a design limit of decision 652)
// `less` is handed `&T`, which holds nothing to write through but values of `T`, so the perform writes all storage a handle may reach (R-OverflowFact clause 8): `v` borrows a `Buf`, which holds a shape, from a parameter no handle reaches (a borrow of it through a `Ref` would be `Shared`, R-ShapeStable at the caller), so `v.len` keeps `i < v.len`. Before decision 835 the loop's `ok = false` also forgot every field read through a borrow; before decision 830 the perform did. `[1, 2]` is sorted: value 1.
//~ OUTCOME value 1
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref as buf_ref};
effect Less<Self_> {
    tail op less(__self: &Self_, other: &Self_) -> Bool;
}

struct K: forget copy {
    k: Int,
}

handler Less__K for Less<K> {
    tail less(__self: &K, other: &K) { __self.k < other.k }
}

canon Less<K> = Less__K;

fn is_sorted<T>[Less: Less<T>](v: &Buf<T>[_]) -> Bool {
    let ok = true;
    for i in 1usize..v.len {
        if Less.less(buf_ref<T>(v, i), buf_ref<T>(v, sub_proved(i, 1usize))) { ok = false } else { () }
    };
    ok
}

fn main[Alloc: Alloc, Free: Free]() -> Int {
    let v: Buf<K>[_] = buf_with_capacity<K>[Alloc](0usize);
    buf_push<K>[Alloc](&mut v, K { k: 1 });
    buf_push<K>[Alloc](&mut v, K { k: 2 });
    let r = if with __h1 = canon Less<K> { is_sorted<K>[__h1](&v) } { 1 } else { 0 };
    destroy v;
    r
}
//| fn is_sorted<T: Less>(v: &Buf<T>) -> Bool {
//|     let ok = true;
//|     for i in 1usize..v.len {
//|         if v[i].less(&v[i - 1usize]) { ok = false }
//|     };
//|     ok
//| }

// corpus.md §5.W.17 A-generic-sort-safe ✅ the M6 stdlib's generic `swap`, insertion `sort`, `is_sorted`, `binary_search -> Option<usize>` and `max_by` over `Buf<T>` with `T: Less`, in safe code, sorting `Buf<Buf<u8>>` and `Buf<Box<K>>` in place (Expressiveness finding 1)
// `swap` moves the last element out (`buf_pop`), rotates it through `buf_replace_checked` and pushes it back, so it needs `Alloc` and declares `T: drops {Alloc}`; the compares hand two element borrows to a `Less` op that keeps neither. Element reads are checked (`Panic`); `is_sorted`'s proved form is A-generic-sort-facts-trait-call (decision 830). Value 12932 (unsorted, then sorted; key at 2, missing, largest at 3, smallest box 2; decision 652).
//~ OUTCOME value 12932
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop, Buf::index as buf_get, Buf::index_ref_checked as buf_ref_checked, Buf::replace_at_checked as buf_replace_checked};
effect Less<Self_> {
    tail op less(__self: &Self_, other: &Self_) -> Bool;
}

struct K: forget copy {
    k: usize,
}

handler Less__K for Less<K> {
    tail less(__self: &K, other: &K) { __self.k < other.k }
}

canon Less<K> = Less__K;

handler Less__Buf for Less<Buf<u8>[_]> {
    tail less(__self: &Buf<u8>[_], other: &Buf<u8>[_]) {
        let r = 2;
        for k in 0usize..__self.len {
            if r == 2 {
                if other.len <= k { r = 0 } else if buf_get<u8>(__self, k) < buf_get<u8>(other, k) { r = 1 } else if buf_get<u8>(other, k) < buf_get<u8>(__self, k) { r = 0 } else { () }
            } else { () }
        };
        if r == 2 { __self.len < other.len } else { r == 1 }
    }
}

canon Less<Buf<u8>[_]> = Less__Buf;

handler Less__Box<T>[Less: Less<T>] for Less<Box[_] T> {
    tail less(__self: &Box[_] T, other: &Box[_] T) { Less.less(&**__self, &**other) }
}

canon<T: canon(Less)> Less<Box[_] T> = Less__Box<T>;

fn exchange<T: drops {Alloc}>[Alloc: Alloc, Panic: Panic](v: &mut Buf<T>[_], i: usize, j: usize) -> Unit {
    match buf_pop<T>(v) {
        Some(last) => {
            let z = if i < v.len {
                if j < v.len {
                    let x = buf_replace_checked<T>[Panic](v, i, last);
                    let y = buf_replace_checked<T>[Panic](v, j, x);
                    buf_replace_checked<T>[Panic](v, i, y)
                } else { buf_replace_checked<T>[Panic](v, i, last) }
            } else if j < v.len { buf_replace_checked<T>[Panic](v, j, last) } else { last };
            buf_push<T>[Alloc](v, z);
        },
        None => (),
    }
}

fn sort<T: drops {Alloc}>[Alloc: Alloc, Panic: Panic, Less: Less<T>](v: &mut Buf<T>[_]) -> Unit {
    for i in 1usize..v.len {
        let j = i;
        for k in 0usize..i {
            if if 0usize < j {
                Less.less(buf_ref_checked<T>[Panic](&*v, j), buf_ref_checked<T>[Panic](&*v, sub[Panic](j, 1usize)))
            } else { false } {
                exchange<T>[Alloc, Panic](v, sub[Panic](j, 1usize), j);
                j = sub[Panic](j, 1usize);
            } else { () }
        }
    }
}

fn is_sorted<T>[Panic: Panic, Less: Less<T>](v: &Buf<T>[_]) -> Bool {
    let ok = true;
    for i in 1usize..v.len {
        if Less.less(buf_ref_checked<T>[Panic](v, i), buf_ref_checked<T>[Panic](v, sub[Panic](i, 1usize))) { ok = false } else { () }
    };
    ok
}

fn binary_search<T>[Panic: Panic, Less: Less<T>](v: &Buf<T>[_], x: &T) -> Option<usize> {
    let lo = 0usize;
    let hi = v.len;
    let found = None<usize>();
    for step in 0usize..64usize {
        if lo < hi {
            let mid = add[Panic](lo, div[Panic](sub[Panic](hi, lo), 2usize));
            if Less.less(buf_ref_checked<T>[Panic](v, mid), x) { lo = add[Panic](mid, 1usize) } else if Less.less(x, buf_ref_checked<T>[Panic](v, mid)) { hi = mid } else {
                found = Some<usize>(mid);
                hi = lo;
            }
        } else { () }
    };
    found
}

fn max_by<T>[Panic: Panic](v: &Buf<T>[_], less: fn(&T, &T) -> Bool) -> Option<usize> {
    if v.len == 0usize { return None<usize>() } else { () };
    let best = 0usize;
    for i in 1usize..v.len {
        if less(buf_ref_checked<T>[Panic](v, best), buf_ref_checked<T>[Panic](v, i)) { best = i } else { () }
    };
    Some<usize>(best)
}

fn word[Alloc: Alloc](a: u8, b: u8) -> Buf<u8>[_] {
    let w = buf_with_capacity<u8>[Alloc](0usize);
    buf_push<u8>[Alloc](&mut w, a) on_abort {
        destroy w;
    };
    buf_push<u8>[Alloc](&mut w, b) on_abort {
        destroy w;
    };
    w
}

fn index(r: Option<usize>) -> usize {
    match r {
        Some(i) => i,
        None => 9usize,
    }
}

fn main[Alloc: Alloc, Free: Free, Panic: Panic]() -> usize {
    let words: Buf<Buf<u8>[_]>[_] = buf_with_capacity<Buf<u8>[_]>[Alloc](0usize);
    buf_push<Buf<u8>[_]>[Alloc](&mut words, word[Alloc](3u8, 1u8));
    buf_push<Buf<u8>[_]>[Alloc](&mut words, word[Alloc](1u8, 2u8));
    buf_push<Buf<u8>[_]>[Alloc](&mut words, word[Alloc](2u8, 9u8));
    buf_push<Buf<u8>[_]>[Alloc](&mut words, word[Alloc](1u8, 1u8));
    let before = if with __h1 = canon Less<Buf<u8>[_]> { is_sorted<Buf<u8>[_]>[Panic, __h1](&words) } { 1usize } else { 0usize };
    with __h2 = canon Less<Buf<u8>[_]> { sort<Buf<u8>[_]>[Alloc, Panic, __h2](&mut words) };
    let after = if with __h3 = canon Less<Buf<u8>[_]> { is_sorted<Buf<u8>[_]>[Panic, __h3](&words) } { 1usize } else { 0usize };
    let key = word[Alloc](2u8, 9u8);
    let at = index(with __h4 = canon Less<Buf<u8>[_]> { binary_search<Buf<u8>[_]>[Panic, __h4](&words, &key) });
    let gone = word[Alloc](2u8, 0u8);
    let missing = index(with __h5 = canon Less<Buf<u8>[_]> { binary_search<Buf<u8>[_]>[Panic, __h5](&words, &gone) });
    let top = index(max_by<Buf<u8>[_]>[Panic](&words, |a: &Buf<u8>[_], b: &Buf<u8>[_]| -> Bool { with __h6 = canon Less<Buf<u8>[_]> { __h6.less(a, b) } }));
    let boxes: Buf<Box[_] K>[_] = buf_with_capacity<Box[_] K>[Alloc](0usize);
    buf_push<Box[_] K>[Alloc](&mut boxes, new[Alloc] K { k: 5usize });
    buf_push<Box[_] K>[Alloc](&mut boxes, new[Alloc] K { k: 2usize });
    buf_push<Box[_] K>[Alloc](&mut boxes, new[Alloc] K { k: 7usize });
    with __h7 = canon Less<Box[_] K> { sort<Box[_] K>[Alloc, Panic, __h7](&mut boxes) };
    let b0 = buf_ref_checked<Box[_] K>[Panic](&boxes, 0usize);
    let first = b0.k;
    destroy key;
    destroy gone;
    destroy words;
    destroy boxes;
    add[Panic](add[Panic](add[Panic](add[Panic](add[Panic](mul[Panic](before, 100000usize), mul[Panic](after, 10000usize)), mul[Panic](at, 1000usize)), mul[Panic](missing, 100usize)), mul[Panic](top, 10usize)), first)
}
//| fn sort<T: Less + drops {Alloc}>(v: &mut Buf<T>) with Alloc, Panic {
//|     for i in 1usize..v.len {
//|         let j = i;
//|         for k in 0usize..i {
//|             if 0usize < j && v[j].less(&v[j - 1usize]) {
//|                 swap(v, j - 1usize, j);
//|                 j = j - 1usize;
//|             }
//|         }
//|     }
//| }

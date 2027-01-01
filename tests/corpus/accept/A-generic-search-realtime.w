// corpus.md §5.W.17 A-generic-search-realtime ✅ `is_sorted`, `binary_search` and `max_by` over `Buf<T>` through an `effect Lt<T>` capability, within `realtime`: counted loops, no allocation, no `Panic` (decision 652)
// The capability of a program-declared effect may be declared under an alias, and so may a callback's capture of one: R-BoundSupply holds the clause row of `WordLt` within `realtime` (formerly R-Residual, decision 652). Indices are kept in range by dominating `if`s: a perform handed `&T` forgets what is known of `v.len`. Value 1023.
//~ OUTCOME value 1023
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get, Buf::index_ref as buf_ref};
effect Lt<T> {
    tail op lt(a: &T, b: &T) -> Bool;
}

handler WordLt for Lt<Buf<u8>[heap]> shared {
    tail lt(a: &Buf<u8>[heap], b: &Buf<u8>[heap]) {
        let r = 2;
        for k in 0usize..a.len {
            if r == 2 {
                if b.len <= k { r = 0 } else if buf_get<u8>(a, k) < buf_get<u8>(b, k) { r = 1 } else if buf_get<u8>(b, k) < buf_get<u8>(a, k) { r = 0 } else { () }
            } else { () }
        };
        if r == 2 { a.len < b.len } else { r == 1 }
    }
}

fn is_sorted<T>[Lt: Lt<T> shared](v: &Buf<T>[_]) -> Bool within realtime {
    let ok = true;
    for i in 1usize..v.len {
        if if i < v.len {
            Lt.lt(buf_ref<T>(v, i), buf_ref<T>(v, sub_proved(i, 1usize)))
        } else { false } { ok = false } else { () }
    };
    ok
}

fn binary_search<T>[Lt: Lt<T> shared](v: &Buf<T>[_], x: &T) -> Option<usize> within realtime {
    let lo = 0usize;
    let hi = v.len;
    let found = None<usize>();
    for step in 0usize..64usize {
        if if lo < hi { hi <= v.len } else { false } {
            let d = sub_proved(hi, lo);
            let h = div_proved(d, 2usize);
            let mid = { lo +% h };
            if if mid < v.len { Lt.lt(buf_ref<T>(v, mid), x) } else { false } { lo = { mid +% 1usize } } else if if mid < v.len { Lt.lt(x, buf_ref<T>(v, mid)) } else { false } { hi = mid } else {
                found = Some<usize>(mid);
                hi = lo;
            }
        } else { () }
    };
    found
}

fn max_by<T>(v: &Buf<T>[_], less: fn(&T, &T) -> Bool) -> Option<usize> within realtime {
    if v.len == 0usize { return None<usize>() } else { () };
    let best = 0usize;
    for i in 1usize..v.len {
        if if if best < v.len { i < v.len } else { false } { less(buf_ref<T>(v, best), buf_ref<T>(v, i)) } else { false } { best = i } else { () }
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
    buf_push<Buf<u8>[_]>[Alloc](&mut words, word[Alloc](1u8, 1u8));
    buf_push<Buf<u8>[_]>[Alloc](&mut words, word[Alloc](1u8, 2u8));
    buf_push<Buf<u8>[_]>[Alloc](&mut words, word[Alloc](2u8, 9u8));
    buf_push<Buf<u8>[_]>[Alloc](&mut words, word[Alloc](3u8, 1u8));
    let key = word[Alloc](2u8, 9u8);
    let r = with __h1 = WordLt {
        let sorted = if is_sorted<Buf<u8>[_]>[__h1](&words) { 1000usize } else { 0usize };
        let at = index(binary_search<Buf<u8>[_]>[__h1](&words, &key));
        let top = index(max_by<Buf<u8>[_]>(&words, |a: &Buf<u8>[heap], b: &Buf<u8>[heap]| -> Bool { __h1.lt(a, b) }));
        add[Panic](add[Panic](sorted, mul[Panic](at, 10usize)), top)
    };
    destroy key;
    destroy words;
    r
}
//| fn binary_search<T>(v: &Buf<T>, x: &T) -> Option<usize> within realtime with Lt<T> shared {
//|     let lo = 0usize;
//|     let hi = v.len;
//|     let found = None;
//|     for step in 0usize..64usize {
//|         if lo < hi && hi <= v.len {
//|             let d = hi - lo;
//|             let h = d / 2usize;
//|             let mid = wrapping { lo + h };
//|             if mid < v.len && lt(&v[mid], x) {
//|                 lo = wrapping { mid + 1usize }
//|             } else if mid < v.len && lt(x, &v[mid]) {
//|                 hi = mid
//|             } else {
//|                 found = Some(mid);
//|                 hi = lo;
//|             }
//|         }
//|     };
//|     found
//| }

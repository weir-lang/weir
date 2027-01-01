// corpus.md §5.W.17 A-generic-sort-max-by-ref ✅ a generic `max_by` returning `Option<&T>`, an element borrow kept across loop iterations and returned (decision 656; formerly R-Escape, R-ShapeStable, decision 652)
// The element node `&v[i]` lends ends with its iteration only as a name: on the back edge `best` depends on the storage of `*v` and its shape node instead. A result declaring no origins may borrow from every parameter, so each caller ties it to the shape node of what each borrowed argument points to (R-ShapeStable clauses 6–7). Value 7.
//~ OUTCOME value 7
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref_checked as buf_ref_checked};
fn max_by<T>[Panic: Panic](v: &Buf<T>[_], less: fn(&T, &T) -> Bool) -> Option<&T> {
    if v.len == 0usize { return None<&T>() } else { () };
    let best = buf_ref_checked<T>[Panic](v, 0usize);
    for __i in 0usize..v.len {
        let x = buf_ref_checked<T>[Panic](v, __i);
        if less(best, x) { best = x } else { () }
    };
    Some<&T>(best)
}

fn main[Alloc: Alloc, Free: Free, Panic: Panic]() -> Int {
    let v: Buf<Int>[_] = buf_with_capacity<Int>[Alloc](0usize);
    buf_push<Int>[Alloc](&mut v, 3);
    buf_push<Int>[Alloc](&mut v, 7);
    let r = match max_by<Int>[Panic](&v, |a: &Int, b: &Int| -> Bool { *a < *b }) {
        Some(x) => *x,
        None => 0,
    };
    destroy v;
    r
}
//| fn max_by<T>(v: &Buf<T>, less: fn(&T, &T) -> Bool) -> Option<&T> with Panic {
//|     if v.len == 0usize { return None };
//|     let best = &v[0usize];
//|     for x in v {
//|         if less(best, x) { best = x }
//|     };
//|     Some(best)
//| }

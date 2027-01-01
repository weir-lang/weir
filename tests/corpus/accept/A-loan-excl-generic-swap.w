// corpus.md §5.S.2 A-loan-excl-generic-swap ✅ a generic `swap<T>` over `&mut Buf<T>` by `buf_pop`, `buf_replace` and `buf_push` (Expressiveness i01)
// `last = buf_pop(v)` holds nothing of `*v`: a result that borrows only through type parameters carries what the argument holds, and the `&mut v` its caller took ended any loan of `*v` stored there; so handing `last` beside `v` is no R-Loan, and `buf_replace` (no capability, seeing `last` only at `T`) keeps the `v.len` facts (decision 644). Value 2.
//~ OUTCOME value 2
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop, Buf::index as buf_get, Buf::replace_at as buf_replace};
fn exchange<T>[al: Alloc](v: &mut Buf<T>, i: usize, j: usize) -> Unit {
    match buf_pop<T>(v) {
        Some(last) => {
            let z = if i < v.len {
                if j < v.len {
                    let x = buf_replace<T>(v, i, last);
                    let y = buf_replace<T>(v, j, x);
                    buf_replace<T>(v, i, y)
                } else { buf_replace<T>(v, i, last) }
            } else { last };
            buf_push<T>[al](v, z);
        },
        None => (),
    }
}
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](2usize);
    buf_push<Int>[a](&mut v, 1);
    buf_push<Int>[a](&mut v, 2);
    exchange<Int>[a](&mut v, 0usize, 1usize);
    let r = if 0usize < v.len { buf_get<Int>(&v, 0usize) } else { 0 };
    destroy[f] v;
    r
}

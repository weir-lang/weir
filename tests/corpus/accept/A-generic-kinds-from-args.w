// corpus.md §5.V A-generic-kinds-from-args ✅ an instance takes its kinds and drop row from its type arguments: `Buf<Buf<u8>>` in a signature and a field, `Option<Box<P>>` returned, a `Buf` of linear values pushed and drained
// Design review 2, finding 3, finding 19 and the known `Option<Box<T>>` gap (decision 642): no struct or enum type parameter takes a `drops` bound, so writing these types checks nothing a destroy does not; `Buf<Tok>` with `Tok: linear` is linear and consumed by `buf_drain`.
//~ OUTCOME value 7
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::reserve as buf_reserve, Buf::try_push as buf_try_push, Buf::drain as buf_drain};
struct P: forget { x: Int }
struct Tok: linear { n: Int }
struct Graph: destruct { adj: Buf<Buf<u8>[home]>[home] }
fn rows(v: &Buf<Buf<u8>[_]>[_]) -> usize { v.len }
fn mk[a: Alloc](x: Int) -> Option<Box[_] P> { Some<Box[_] P>(new[a] P { x: x }) }
fn eat(t: Tok) -> Unit { discard t }
fn main[a: Alloc, f: Free]() -> Int {
    let inner = buf_with_capacity<u8>[a](1usize);
    buf_push<u8>[a](&mut inner, 3u8);
    let outer = buf_with_capacity<Buf<u8>[heap]>[a](1usize);
    buf_push<Buf<u8>[heap]>[a](&mut outer, inner);
    let three = if 0usize < rows(&outer) { 3 } else { 0 };
    let g = Graph { adj: outer };
    destroy g;
    let four = match mk[a](4) {
        Some(b) => { let x = (*b).x; destroy b; x },
        None => 0,
    };
    let toks = buf_with_capacity<Tok>[a](1usize);
    match buf_try_push<Tok>(&mut toks, Tok { n: 1 }) {
        Ok(u) => u,
        Err(t) => eat(t),
    };
    buf_reserve<Tok>[a](&mut toks, 1usize);
    match buf_try_push<Tok>(&mut toks, Tok { n: 2 }) {
        Ok(u) => u,
        Err(t) => eat(t),
    };
    buf_drain<Tok>[f](toks, |t: Tok| -> Unit { eat(t) });
    three +% four
}

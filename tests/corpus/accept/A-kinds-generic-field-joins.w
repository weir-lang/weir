// corpus.md §5.V A-kinds-generic-field-joins ✅ R-Kinds clauses 3 and 5: a generic declaration reads a non-bare field with each type parameter at `forget`, so `O<T: linear>` may hold an `Option<T>` and each instance joins its argument (decision 13090)
// `O<Tok>`, `W<Tok>` and `E<Tok>` are linear by their argument and taken apart; `O<Int>` and `E<Int>` own nothing, and `W<Int>` is destroyed. Before decision 13090 every declaration here was R-Kinds (spikes/frees-linear k1, k2).
//~ OUTCOME value 15
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::try_push as buf_try_push, Buf::drain as buf_drain};
struct Tok: linear { n: Int }
struct O<T: linear>: destruct { o: Option<T> }
struct W<T: linear>: destruct { b: Buf<T>[home] }
enum E<T: linear>: forget { Held(Option<T>), Empty }
fn eat(t: Tok) -> Int { match t { Tok(n) => n } }
fn open<T: linear>(o: O<T>) -> Option<T> { match o { O(x) => x } }
fn main[a: Alloc, f: Free]() -> Int {
    let three = match open<Tok>(O<Tok> { o: Some<Tok>(Tok { n: 3 }) }) {
        Some(t) => eat(t),
        None => 0,
    };
    let four = match open<Int>(O<Int> { o: Some<Int>(4) }) { Some(n) => n, None => 0 };
    let toks = buf_with_capacity<Tok>[a](1usize);
    match buf_try_push<Tok>(&mut toks, Tok { n: 5 }) {
        Ok(u) => u,
        Err(t) => { let k = eat(t); () },
    };
    let w = W<Tok> { b: toks };
    let five = match w { W(b) => {
        buf_drain<Tok>[f](b, |t: Tok| -> Unit { let k = eat(t); () });
        5
    } };
    let ints = W<Int> { b: buf_with_capacity<Int>[a](1usize) };
    destroy[f] ints;
    let e = Held<Tok>(Some<Tok>(Tok { n: 1 }));
    let one = match e {
        Held(x) => match x { Some(t) => eat(t), None => 0 },
        Empty => 0,
    };
    let plain = Held<Int>(Some<Int>(2));
    let two = match plain { Held(x) => match x { Some(n) => n, None => 0 }, Empty => 0 };
    three +% four +% five +% one +% two
}

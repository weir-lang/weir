// corpus.md §5.M.1 A-tparam-shadows-homed-item ✅ W-Name: a declaration's type parameter shadows an item of the same name when homes are computed, so a user `struct T` and `enum U` with home-relative fields leave the prelude's `Option<T>`, `Buf<T>` and a user `enum Wrap<T>` unhomed (value 4213)
// Decision 580: `Homes::new` read each struct's fields and each enum's payloads without the declaration's type parameters, so `T` in `enum Option<T> { Some(T) }` was the user's homed `T`, `Option` was taken for homed, and every prelude signature naming `Option<T>` was W-Type. An enum's type parameter may be named like an item (W-Name constrains those of a `fn`, `handler` or struct), so `Wrap<T>` is the user-visible form. Value 4·1000 + 2·100 + 1·10 + 3.
//~ OUTCOME value 4213
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop};
struct P: forget { x: Int }
struct T: destruct { b: Box[home] P }
enum U: destruct { Held(Box[home] P), Empty }
enum Wrap<T>: forget { One(T), Nil }
fn unwrap_or(w: Wrap<Int>, d: Int) -> Int { match w { One(v) => v, Nil => d } }
fn main[al: Alloc, fr: Free]() -> Int {
    let v = buf_with_capacity<Int>[al](1usize);
    buf_push<Int>[al](&mut v, 4);
    let top = match buf_pop<Int>(&mut v) { Some(x) => x, None => 0 };
    destroy[fr] v;
    let t: T[heap] = T { b: new[al] P { x: 2 } };
    let n = t.b.x;
    destroy t;
    let u: U[heap] = Held(new[al] P { x: 1 });
    let m = match u { Held(b) => { let k = b.x; destroy b; k }, Empty => 0 };
    top *% 1000 +% n *% 100 +% m *% 10 +% unwrap_or(One<Int>(3), 0)
}

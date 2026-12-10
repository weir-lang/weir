// corpus.md §5.V A-generic-recursion-same-args ✅ Recursion at the same or at closed type arguments, and a larger argument off any cycle, monomorphise finitely (value 106)
// `count<T>` → `count<T>`, `ping<T>` ↔ `pong<T>`, `deep<T>` → `deep<Int>`, and `deep` → `some_of<Option<T>>`, which never calls back.
// `Rc[heap] L<T>` is `destruct` (decision 399), so `L` is `destruct` and its `Cons` tail is destroyed with the heap `Free`.
//~ OUTCOME value 106
enum L<T: forget>: destruct { Nil, Cons(T, Rc[heap] L<T>) }
fn count<T: copy>(n: Int, x: T) -> Int { if n == 0 { 0 } else { 1 +% count<T>(n -% 1, x) } }
fn ping<T: copy>(n: Int, x: T) -> Int { if n == 0 { 0 } else { pong<T>(n -% 1, x) +% 1 } }
fn pong<T: copy>(n: Int, x: T) -> Int { if n == 0 { 10 } else { ping<T>(n -% 1, x) } }
fn some_of<T: copy>(x: T) -> Option<T> { Some<T>(x) }
fn deep<T: copy>(n: Int, x: T) -> Int {
    if n == 0 { match some_of<Option<T>>(Some<T>(x)) { Some(_) => 100, None => 0 } } else { deep<Int>(n -% 1, n) }
}
fn main[fr: Free[heap]]() -> Int {
    let l = Nil<Bool>();
    let k = match l { Nil => 1, Cons(_, r) => { destroy r; 0 } };
    count<Bool>(3, true) +% ping<Int>(4, 7) +% deep<Bool>(2, false) +% k
}

// corpus.md §5.V R-polyrec-enum-rc ❌ W-Type
//~ ERROR W-Type @4
// `L<T>` names `L<Option<T>>` behind an `Rc`: the size is finite, but its layouts and glue are not (W-Type clause 13).
enum L<T: forget>: destruct { Nil, Cons(T, Rc[heap] L<Option<T>>) }
fn len<T: forget copy>[fr: Free[heap]](l: L<T>) -> Int { match l { Nil => 0, Cons(x, r) => { destroy r; 1 } } }
fn main[fr: Free[heap]]() -> Int { len<Int>[fr](Nil<Int>()) }

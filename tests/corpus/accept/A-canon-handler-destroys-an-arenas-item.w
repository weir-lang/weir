// corpus.md §5.K.208 A-canon-handler-destroys-an-arenas-item ✅ R-DropRow clause 9: a canonical handler given the heap's allocator destroys a `Box[r] Int`, which `r`'s owner frees (value 0)
// The native instance forgot the region its type argument named, and freed the arena's box through the heap: `double free` (decision 16689).
//~ OUTCOME value 0
effect It<Self_, Item> { fallible op next(s: &mut Self_) -> Unit row { Alloc }; }
struct Gn<T>: destruct { b: Option<T> }
handler Gs<T>[a: Alloc] for It<Gn<T>, T> { fallible next(s: &mut Gn<T>) { match replace(&mut (*s).b, None<T>()) { Some(x) => { destroy x }, None => () } } }
canon<T> It<Gn<T>, T> = Gs<T>;
fn main[al: Alloc]() -> Int {
  let r = arena[al]();
  with r {
    let i = Gn<Box[r] Int> { b: Some<Box[r] Int>(new[r.alloc] (3)) };
    with g = canon It<Gn<Box[r] Int>, Box[r] Int>[al] { g.next(&mut i) };
    destroy[r.alloc] i
  };
  destroy r;
  0
}

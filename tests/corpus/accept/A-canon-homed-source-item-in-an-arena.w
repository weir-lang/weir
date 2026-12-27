// corpus.md §5.K.208 A-canon-homed-source-item-in-an-arena ✅ R-Canon: an adapter whose own item is `Int` destroys its source's, found through the source's `canon` bound: a `Box[r] Int`, which `r`'s owner frees, though the adapter is given the heap's allocator (value 1)
// Native resolved the bound without the installation's regions and freed the arena's box through the heap: `double free` (decision 16693).
//~ OUTCOME value 1
effect It<Self_, Item> { fallible op next(s: &mut Self_) -> Option<Item> row { Alloc }; }
struct Sk: destruct { b: Option<Box[home] Int> }
handler Sks for It<Sk[_], Box[_] Int> { fallible next(s: &mut Sk[_]) { replace(&mut s.b, None<Box[_] Int>()) } }
canon It<Sk[_], Box[_] Int> = Sks;
struct M<I>: destruct { inner: I }
handler Ml<I: canon(It<A>), A>[a: Alloc] for It<M<I>, Int> { fallible next(s: &mut M<I>) { with h = canon It<I, A>[a] { match h.next(&mut s.inner) { Some(x) => { destroy x; Some<Int>(1) }, None => None<Int>() } } } }
canon<I: canon(It<A>), A> It<M<I>, Int> = Ml<I, A>;
fn main[al: Alloc]() -> Int {
  let r = arena[al]();
  let v = with r {
    let i = M<Sk[r]> { inner: Sk { b: Some<Box[r] Int>(new[r.alloc] (5)) } };
    let v = with g = canon It<M<Sk[r]>, Int>[al] { match g.next(&mut i) { Some(x) => x, None => 0 } };
    destroy[r.alloc] i;
    v
  };
  destroy r;
  v
}

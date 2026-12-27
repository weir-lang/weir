// corpus.md §5.K.208 A-canon-adapter-item-in-the-served-region ✅ R-Canon: an adapter's canonical handler finds its item through its source's `canon` bound, installed at `Box[r] Int` with `r.alloc`, through one adapter and through two (value 2)
// The bound determined the item as the source's declaration writes it, `Box[_] Int`, and the instance's `r` was compared with that `_`: R-Canon (decision 16689).
//~ OUTCOME value 2
effect It<Self_, Item> { fallible op next(s: &mut Self_) -> Option<Item> row { Alloc }; }
struct Sr: forget { n: Int }
handler Src[a: Alloc] for It<Sr, Box[_] Int> { fallible next(s: &mut Sr) { Some<Box[_] Int>(new[a] (1)) } }
canon It<Sr, Box[_] Int> = Src;
struct F<I>: destruct { inner: I }
handler Fl<I: canon(It<A>), A>[a: Alloc] for It<F<I>, A> {
    fallible next(s: &mut F<I>) { with h = canon It<I, A>[a] { match h.next(&mut s.inner) { Some(x) => { destroy x }, None => () }; h.next(&mut s.inner) } }
}
canon<I: canon(It<A>), A> It<F<I>, A> = Fl<I, A>;
fn main[al: Alloc]() -> Int {
    let r = arena[al]();
    let v = with r {
        let i = F<Sr> { inner: Sr { n: 0 } };
        let one = with g = canon It<F<Sr>, Box[r] Int>[r.alloc] { match g.next(&mut i) { Some(x) => { let v = *x; destroy[r.alloc] x; v }, None => 0 } };
        let j = F<F<Sr>> { inner: F<Sr> { inner: Sr { n: 0 } } };
        one +% with g = canon It<F<F<Sr>>, Box[r] Int>[r.alloc] { match g.next(&mut j) { Some(x) => { let v = *x; destroy[r.alloc] x; v }, None => 0 } }
    };
    destroy r;
    v
}

// corpus.md §5.K.208 R-canon-adapter-item-of-another-region ❌ R-Canon: an adapter over a source that allocates its items by the served capability is installed at `Box[s] Int` with a capability serving `heap`, so its heap box would be held as one of `s`
// The bound determined the item as the source's declaration writes it and the instance's region was matched aside, so nothing asked the source for an item in `s` (hole, decision 16689).
//~ ERROR R-Canon @16
//~ UNCHECKED violation region-identity
effect It<Self_, Item> { fallible op next(s: &mut Self_) -> Option<Item> row { Alloc }; }
struct Sr: forget { n: Int }
handler Src[a: Alloc] for It<Sr, Box[_] Int> { fallible next(s: &mut Sr) { Some<Box[_] Int>(new[a] (1)) } }
canon It<Sr, Box[_] Int> = Src;
struct F<I>: destruct { inner: I }
handler Fl<I: canon(It<A>), A>[a: Alloc] for It<F<I>, A> {
    fallible next(s: &mut F<I>) { with h = canon It<I, A>[a] { h.next(&mut s.inner) } }
}
canon<I: canon(It<A>), A> It<F<I>, A> = Fl<I, A>;
fn go<s: region>[a: Alloc[s], b: Alloc]() -> Box[s] Int {
    let i = F<Sr> { inner: Sr { n: 0 } };
    with g = canon It<F<Sr>, Box[s] Int>[b] { match g.next(&mut i) { Some(x) => x, None => new[a] (2) } }
}
fn main[al: Alloc]() -> Int {
    let r = arena[al]();
    let x = with r { go[al, r.alloc]() };
    destroy r;
    let v = *x;
    destroy[al] x;
    v
}

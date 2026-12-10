// corpus.md §5.K.168 R-canon-field-binder-served ❌ R-Canon: a field loop of `growall<T: reflect struct(Grow)>` installs `canon Grow<f>` with a local arena's capabilities: a field whose `Grow` is region-bound grows in that arena, while each instantiation resolves the field in `growall`'s `_`
// Decision 4565 (hole, found by the R-Canon simplification attempt, decision 4551). A field binder resolved through its loop's `reflect` bound with no region check, while a type parameter's `canon` bound takes capabilities serving `_` where the trait row serves a region (R-Canon clause 8). Unchecked, `GrowN`'s clause frees the heap box with the arena's `Free` (ambient monitor).
//~ ERROR R-Canon @15
//~ UNCHECKED violation ambient
effect Grow<Self_> { fallible op grow(__self: &mut Self_) -> Unit row { Alloc, Free }; }
struct P: forget { n: Int }
struct N: destruct { b: Box[home] P }
handler GrowN[al: Alloc, fr: Free] for Grow<N[_]> {
    fallible grow(__self: &mut N[_]) { let old = replace(&mut __self.b, new[al] P { n: 9 }); destroy[fr] old; () }
}
canon Grow<N[_]> = GrowN;
struct W: destruct { n: N[home] }
fn growall<T: reflect struct(Grow)>[al: Alloc](x: &mut T) -> Unit {
    let b = arena[al]();
    with b { comptime for f in fields<T>() { with h = canon Grow<f>[b.alloc, b.free] { h.grow(&mut x.[f]) } } };
    destroy b;
    ()
}
fn main[al: Alloc, fr: Free]() -> Int {
    let w = W { n: N { b: new[al] P { n: 1 } } };
    growall<W>[al](&mut w);
    let n = w.n.b.n;
    destroy[fr] w;
    n
}

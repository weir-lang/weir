// corpus.md §5.K.168 R-canon-reflect-bound-served ❌ R-Reflect: `growall<T: reflect struct(Grow)>[al: Alloc]` called with an arena's `Alloc` at `T = W`, whose field `N[heap]` has a region-bound `Grow`: the field resolved in `_`, not in the arena `growall`'s `_` is at the call, so its handler grew the heap value through the arena
// Decision 4565 (hole, found by the R-Canon simplification attempt, decision 4551). A `reflect` bound's field types resolved at the instantiation in the root's `_` whatever region the callee's `_` was there, while a `canon` bound's argument resolves in that region (R-Canon clause 8). Unchecked, `GrowN`'s clause frees the heap box with the arena's `Free` (ambient monitor).
//~ ERROR R-Reflect @19
//~ UNCHECKED violation ambient
effect Grow<Self_> { fallible op grow(__self: &mut Self_) -> Unit row { Alloc, Free }; }
struct P: forget { n: Int }
struct N: destruct { b: Box[home] P }
handler GrowN[al: Alloc, fr: Free] for Grow<N[_]> {
    fallible grow(__self: &mut N[_]) { let old = replace(&mut __self.b, new[al] P { n: 9 }); destroy[fr] old; () }
}
canon Grow<N[_]> = GrowN;
struct W: destruct { n: N[home] }
fn growall<T: reflect struct(Grow)>[al: Alloc, fr: Free](x: &mut T) -> Unit {
    comptime for f in fields<T>() { with h = canon Grow<f>[al, fr] { h.grow(&mut x.[f]) } }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    let w = W { n: N { b: new[al] P { n: 1 } } };
    with a { growall<W>[a.alloc, a.free](&mut w) };
    destroy a;
    let n = w.n.b.n;
    destroy[fr] w;
    n
}

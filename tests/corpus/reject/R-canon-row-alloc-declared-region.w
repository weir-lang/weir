// corpus.md §5.K.168 R-canon-row-alloc-declared-region ❌ R-Canon: a canonical handler's row `Alloc` declared `Alloc[heap]` (`MkX` for `Make<X>`, `X` holding a `Box[heap] Res`) is installed with an arena's `alloc`, so the box typed in `heap` lives in the arena
// Decision 2907 (hole 2802). An installation supplies the trait row's `Alloc` serving its own region, which no declaration names, so a row capability declaring a region (`al: Alloc[heap]`) is R-Canon at the `canon` as one serving `_` is. Unchecked, the arena is released with the box live in `x`.
//~ ERROR R-Canon @9
//~ UNCHECKED violation region-identity
effect Make<Self_> { fallible op make(n: Int) -> Self_ row { Alloc }; }
struct Res: forget { n: Int }
struct X: destruct { b: Box[heap] Res }
handler MkX[al: Alloc[heap]] for Make<X> { fallible make(n: Int) { X { b: new[al] Res { n: n } } } }
canon Make<X> = MkX;
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    let x = with a { with h = canon Make<X>[a.alloc] { h.make(5) } };
    destroy a;
    let n = x.b.n;
    destroy x;
    n
}
// Decision 12709: unchecked, region-identity reports the type naming a region its storage is not in before the run reaches what the header describes.

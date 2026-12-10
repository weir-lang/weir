// corpus.md §5.K.168 R-canon-row-alloc-region-stored ❌ R-Canon: R-canon-row-alloc-region's box stored into a field of a struct allocated before the arena (`replace(&mut w.b, p)`), read after `destroy a`
// Decision 2907 (hole 2802): R-Canon at the `canon`, as R-canon-row-alloc-region. Before it, decision 2800: a store hands its holder what the stored value depends on (R-Store clause 1), so `w` depended on `a` and the reads were R-Escape; that dependency is removed as subsumed. Unchecked, the arena is released with the box live in `w`.
//~ ERROR R-Canon @13
//~ UNCHECKED violation region-identity
effect Decode<Self_> { fallible op decode(n: Int) -> Self_ row { Alloc }; }
struct Res: forget { n: Int }
struct W: forget { b: Box[heap] Res }
handler DecBox[al: Alloc] for Decode<Box[_] Res> { fallible decode(n: Int) { new[al] Res { n: n } } }
canon Decode<Box[_] Res> = DecBox;
fn main[al: Alloc]() -> Int {
    let w = W { b: new[al] Res { n: 1 } };
    let a = arena[al]();
    let p = with a { with h = canon Decode<Box[heap] Res>[a.alloc] { h.decode(5) } };
    let old = replace(&mut w.b, p);
    destroy old;
    destroy a;
    let n = w.b.n;
    destroy w;
    n
}
// Decision 12709: unchecked, region-identity reports the type naming a region its storage is not in before the run reaches what the header describes.

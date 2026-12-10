// corpus.md §5.K.168 R-canon-row-alloc-region-payload ❌ R-Canon: R-canon-row-alloc-region's box as an enum payload, bound by value in a `match` after `destroy a`
// Decision 2907 (hole 2802): R-Canon at the `canon`, as R-canon-row-alloc-region. Before it, decision 2800 kept the region binders among the origins of a value owning region storage, the variant literal's and the payload binder's too (R-Escape clause 1), so the `match` and the read were R-Escape; that dependency is removed as subsumed. Unchecked, the arena is released with the box live.
//~ ERROR R-Canon @12
//~ UNCHECKED violation region-identity
effect Decode<Self_> { fallible op decode(n: Int) -> Self_ row { Alloc }; }
struct Res: forget { n: Int }
enum W: forget { One(Box[heap] Res), Zero }
handler DecBox[al: Alloc] for Decode<Box[_] Res> { fallible decode(n: Int) { new[al] Res { n: n } } }
canon Decode<Box[_] Res> = DecBox;
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let w = with a { One(with h = canon Decode<Box[heap] Res>[a.alloc] { h.decode(5) }) };
    destroy a;
    match w {
        One(p) => { let n = p.n; destroy p; n },
        Zero => 0,
    }
}
// Decision 12709: unchecked, region-identity reports the type naming a region its storage is not in before the run reaches what the header describes.

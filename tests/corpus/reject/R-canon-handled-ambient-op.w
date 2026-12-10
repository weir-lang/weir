// corpus.md §5.K.168 R-canon-handled-ambient-op ❌ R-Canon: a canonical handler for `K2<Box[_] P>` returns its argument as the op's `Box[_] P`, which an installation types in its own region, not the instance's
// Decision 4373 (hole, found by the R-Canon §2.3 attempt, decision 4370). The handler's `_` is both the region its handled type names, matched aside, and the one its op signature names, which an installation fixes to its own (`heap` in `main`): the arena box comes back typed `heap`. R-Canon clause 8 now rejects a handled type in `_` where an op names `_` beside `Self`. Unchecked, the arena is released with the box live.
//~ ERROR R-Canon @8
//~ UNCHECKED violation region-liveness
effect K2<Self_> { tail op k(x: Self_) -> Box[_] P row {}; }
struct P: forget { n: Int }
handler Id for K2<Box[_] P> { tail k(x: Box[_] P) { x } }
canon K2<Box[_] P> = Id;
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    let b = with a { new[a.alloc] P { n: 7 } };
    let c = with h = canon K2<Box[a] P> { h.k(b) };
    destroy a;
    let n = c.n;
    destroy[fr] c;
    n
}

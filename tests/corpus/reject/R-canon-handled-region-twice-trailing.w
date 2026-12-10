// corpus.md §5.K.168 R-canon-handled-region-twice-trailing ❌ R-Canon: a canonical handler for `G<W<Ref[_] R>, Ref[_] R>` hands out the ref its `Self` holds as the trait's other argument, installed with that argument in another region, which does not resolve
// Decision 4371 (hole, found by the R-Canon §2.3 attempt, decision 4370): R-canon-handled-region-twice across `Self` and an argument after it; since decision 4551 the installation is R-Canon (R-Canon clause 8). Unchecked, the ref of the inner arena is typed in the outer one and read after the inner is released.
//~ ERROR R-Canon @15
//~ UNCHECKED violation region-identity
effect G<Self_, A> { tail op get(__self: &Self_) -> A row {}; }
struct R: forget { n: Int }
struct W<T>: forget { x: T }
handler Hg for G<W<Ref[_] R>, Ref[_] R> { tail get(__self: &W<Ref[_] R>) { __self.x } }
canon G<W<Ref[_] R>, Ref[_] R> = Hg;
fn main[al: Alloc]() -> Int {
    let a1 = arena[al]();
    let r = {
        let a2 = arena[al]();
        let w = W<Ref[a2] R> { x: alloc_ref(a2, R { n: 2 }) };
        let r = with h = canon G<W<Ref[a2] R>, Ref[a1] R> { h.get(&w) };
        destroy a2;
        r
    };
    let n = r.n;
    destroy a1;
    n
}
// Decision 12709: unchecked, region-identity reports the type naming a region its storage is not in before the run reaches what the header describes.

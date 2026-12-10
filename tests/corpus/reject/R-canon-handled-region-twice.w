// corpus.md §5.K.168 R-canon-handled-region-twice ❌ R-Canon: a canonical handler for `Swap<P2<Ref[_] R, Ref[_] R>>` swaps the two refs, installed at an instance holding them in two arenas, which does not resolve: the two `_` bind to one region
// Decision 4371 (hole, found by the R-Canon §2.3 attempt, decision 4370): matched regions aside, the handler took for one what the instance kept in two arenas. Since decision 4551 resolution binds a region the handled types name twice to one region (R-Canon clause 8), so the installation is R-Canon, not the `canon` (A-canon-handled-region-twice-one). Unchecked, `r` reads an `R` of the released arena.
//~ ERROR R-Canon @19
//~ UNCHECKED violation region-liveness
effect Swap<Self_> { tail op swap(__self: &mut Self_) -> Unit row {}; }
struct R: forget { n: Int }
struct P2<A, B>: forget { a: A, b: B }
handler Sw for Swap<P2<Ref[_] R, Ref[_] R>> {
    tail swap(__self: &mut P2<Ref[_] R, Ref[_] R>) {
        let t = __self.a; __self.a = __self.b; __self.b = t; ()
    }
}
canon Swap<P2<Ref[_] R, Ref[_] R>> = Sw;
fn main[al: Alloc]() -> Int {
    let a1 = arena[al]();
    let r = {
        let a2 = arena[al]();
        let x = P2<Ref[a1] R, Ref[a2] R> { a: alloc_ref(a1, R { n: 1 }), b: alloc_ref(a2, R { n: 2 }) };
        with h = canon Swap<P2<Ref[a1] R, Ref[a2] R>> { h.swap(&mut x) };
        let r = replace(&mut x.a, alloc_ref(a1, R { n: 3 }));
        destroy a2;
        r
    };
    let n = r.n;
    destroy a1;
    n
}

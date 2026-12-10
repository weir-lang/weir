// corpus.md §5.K.168 A-canon-handled-region-twice-one ✅ R-Canon: R-canon-handled-region-twice's `Sw` installed at `P2<Ref[a1] R, Ref[a1] R>`, both refs in one arena, which the two `_` it names bind to (value 2)
// Decision 4551 (R-Canon §2.3 attempt): a region the handled types name twice is bound to one region at resolution rather than rejected at the `canon` (decision 4371), so the swap is installed where the instance keeps both places in one region.
//~ OUTCOME value 2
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
    let x = P2<Ref[a1] R, Ref[a1] R> { a: alloc_ref(a1, R { n: 1 }), b: alloc_ref(a1, R { n: 2 }) };
    with h = canon Swap<P2<Ref[a1] R, Ref[a1] R>> { h.swap(&mut x) };
    let n = x.a.n;
    destroy a1;
    n
}

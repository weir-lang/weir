// corpus.md §5.K.168 R-canon-param-twice-determined ❌ R-Canon: `canon<T> G<W<O<T>>, O<T>>` (an `IntoIter`-shaped impl, its item type determined by `Self`) installed with the item in another region than `Self` holds it
// Decision 4372 (hole, found by the R-Canon §2.3 attempt, decision 4370): R-canon-param-twice-regions where the second place is the argument `Self` determines (decision 4065). Unchecked, `take` hands out the inner arena's ref typed in the outer one.
//~ ERROR R-Canon @16
//~ UNCHECKED violation region-identity
effect G<Self_, A> { tail op take(__self: &mut Self_) -> A row {}; }
struct R: forget { n: Int }
enum O<T: forget owned>: forget { S(T), N }
struct W<T>: forget { x: T }
handler Hg<T: forget owned> for G<W<O<T>>, O<T>> { tail take(__self: &mut W<O<T>>) { replace(&mut __self.x, N<T>) } }
canon<T: forget owned> G<W<O<T>>, O<T>> = Hg<T>;
fn main[al: Alloc]() -> Int {
    let a1 = arena[al]();
    let r = {
        let a2 = arena[al]();
        let w = W<O<Ref[a2] R>> { x: S<Ref[a2] R>(alloc_ref(a2, R { n: 2 })) };
        let r = with h = canon G<W<O<Ref[a2] R>>, O<Ref[a1] R>> { h.take(&mut w) };
        destroy a2;
        r
    };
    let n = match r { S(p) => p.n, N => 0 };
    destroy a1;
    n
}
// Decision 12709: unchecked, region-identity reports the type naming a region its storage is not in before the run reaches what the header describes.

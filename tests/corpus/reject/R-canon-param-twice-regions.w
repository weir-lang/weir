// corpus.md §5.K.168 R-canon-param-twice-regions ❌ R-Canon: `canon<T> Swap<P2<O<T>, O<T>>>` installed at `P2<O<Ref[a1] R>, O<Ref[a2] R>>`, which binds `T` at two regions; the handler swaps the two places
// Decision 4372 (hole, found by the R-Canon §2.3 attempt, decision 4370). Resolution bound a declaration's parameter at its first place and compared the second up to regions, so the handler took two types for one; it now binds each parameter at one type, regions included (R-Canon clause 5), and R-Canon at the installation. Unchecked, the ref of the released arena is read.
//~ ERROR R-Canon @23
//~ UNCHECKED violation region-liveness
effect Swap<Self_> { tail op swap(__self: &mut Self_) -> Unit row {}; }
struct R: forget { n: Int }
enum O<T: forget owned>: forget { S(T), N }
struct P2<A, B>: forget { a: A, b: B }
handler Sw<T: forget owned> for Swap<P2<O<T>, O<T>>> {
    tail swap(__self: &mut P2<O<T>, O<T>>) {
        let x = replace(&mut __self.a, N<T>);
        let y = replace(&mut __self.b, x);
        let z = replace(&mut __self.a, y); destroy z;
        ()
    }
}
canon<T: forget owned> Swap<P2<O<T>, O<T>>> = Sw<T>;
fn main[al: Alloc]() -> Int {
    let a1 = arena[al]();
    let r = {
        let a2 = arena[al]();
        let x = P2<O<Ref[a1] R>, O<Ref[a2] R>> { a: S<Ref[a1] R>(alloc_ref(a1, R { n: 1 })), b: S<Ref[a2] R>(alloc_ref(a2, R { n: 2 })) };
        with h = canon Swap<P2<O<Ref[a1] R>, O<Ref[a2] R>>> { h.swap(&mut x) };
        let r = replace(&mut x.a, N<Ref[a1] R>);
        destroy a2;
        r
    };
    let n = match r { S(p) => p.n, N => 0 };
    destroy a1;
    n
}

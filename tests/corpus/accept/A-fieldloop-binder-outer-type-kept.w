// corpus.md §5.W.17 A-fieldloop-binder-outer-type-kept ✅ W-Name, W-FieldLoop: field binders spelled like no type parameter in scope read the outer types inside their loops as written there; a sibling loop reuses a binder's spelling, and a binder may be spelled like a struct
// Decision 9730: the accepted neighbours of R-reflect-field-binder-shadows-tparam-assign and R-fieldloop-binder-shadows-enclosing-binder. `s: &P` is written inside the loop and still names the parameter; the inner loop's `g` differs from the enclosing `f`; the second loop over `Q` binds `f` again once the first has ended; the binder `Point` names `P`'s field type inside its loop (decision 3793: a type parameter may be spelled like an item). Trace `x, int, a, x, int, y, int, b, x, int, y, int, int, a, b`, value 0.
//~ OUTCOME value 0
//~ TRACE x, int, a, x, int, y, int, b, x, int, y, int, int, a, b
effect Out { tail op put(s: Str) -> Unit; }
effect Format<Self_> { tail op fmt(__self: &Self_) -> Unit row { Out }; }
handler FormatInt[o: Out] for Format<Int> { tail fmt(__self: &Int) { o.put("int") } }
canon Format<Int> = FormatInt;
handler DeriveFormat<T: reflect struct(Format)>[o: Out] for Format<T> {
    tail fmt(__self: &T) { comptime for g in fields<T>() { o.put(g.name); with h = canon Format<g>[o] { h.fmt(&__self.[g]) } } }
}
struct Point: forget copy { x: Int, y: Int }
struct Pair: forget copy { a: Point, b: Point }
canon Format<Point> = DeriveFormat<Point>;
struct Solo: forget copy { x: Int }
fn probe<P: reflect struct(Format), Q: reflect struct(Format)>[o: Out](x: &P, y: &Q) -> Unit {
    comptime for f in fields<P>() {
        let s: &P = x;
        o.put(f.name);
        with h = canon Format<f>[o] { h.fmt(&s.[f]) };
        comptime for g in fields<Q>() { o.put(g.name); with h = canon Format<g>[o] { h.fmt(&y.[g]) } }
    };
    comptime for Point in fields<P>() { with h = canon Format<Point>[o] { h.fmt(&x.[Point]) } };
    comptime for f in fields<Q>() { o.put(f.name) }
}
handler Print for Out { tail put(s: Str) { event(s) } }
fn main() -> Int {
    let p = Solo { x: 1 };
    let q = Pair { a: Point { x: 3, y: 4 }, b: Point { x: 5, y: 6 } };
    with o = Print { probe<Solo, Pair>[o](&p, &q) };
    0
}

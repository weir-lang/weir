// corpus.md §5.W.17 R-fieldloop-binder-shadows-enclosing-binder ❌ W-Name: an inner field binder named like the enclosing one (`for f in fields<Q>()` inside `for f in fields<P>()`) captures `s: &f`, written in the outer loop, so a field of `P` is handed as a field of `Q`; unchecked, `.[g]` applies to an `Int`
// Decision 9730: W-Name clause 5 counts an enclosing field binder as a type parameter in scope.
//~ ERROR W-Name @19
//~ UNCHECKED ill-formed
effect Out { tail op put(s: Str) -> Unit; }
effect Format<Self_> { tail op fmt(__self: &Self_) -> Unit row { Out }; }
handler FormatInt[o: Out] for Format<Int> { tail fmt(__self: &Int) { o.put("int") } }
canon Format<Int> = FormatInt;
handler DeriveFormat<T: reflect struct(Format)>[o: Out] for Format<T> {
    tail fmt(__self: &T) { comptime for g in fields<T>() { with h = canon Format<g>[o] { h.fmt(&__self.[g]) } } }
}
struct Point: forget copy { x: Int, y: Int }
struct Pair: forget copy { a: Point, b: Point }
canon Format<Point> = DeriveFormat<Point>;
handler Print for Out { tail put(s: Str) { event(s) } }
fn probe<P: reflect struct(Format), Q: reflect struct(Format)>[o: Out](x: &P, y: &Q) -> Unit {
    comptime for f in fields<P>() {
        let s: &f = &x.[f];
        comptime for f in fields<Q>() { with h = canon Format<f>[o] { h.fmt(s) } }
    }
}
fn main() -> Int {
    let p = Point { x: 1, y: 2 };
    let q = Pair { a: Point { x: 3, y: 4 }, b: Point { x: 5, y: 6 } };
    with o = Print { probe<Point, Pair>[o](&p, &q) };
    0
}

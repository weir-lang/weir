// corpus.md §5.W.17 R-reflect-lit-binder-shadows-tparam ❌ W-Name: a reflected literal's field binder named like the type parameter it builds (`T { [T]: *x }`) captures `x: &T`, written outside it, so the whole `*x` typed as each field; unchecked, the `Int` formatter is handed a `Point`
// Decision 9730: W-Name clause 5 at the binder of `T { [f]: e }`, as at a `comptime for`'s (R-reflect-field-binder-shadows-tparam-assign).
//~ ERROR W-Name @16
//~ UNCHECKED ill-formed
effect Out { tail op put(s: Str) -> Unit; }
effect Format<Self_> { tail op fmt(__self: &Self_) -> Unit row { Out }; }
handler FormatInt[o: Out] for Format<Int> { tail fmt(__self: &Int) { let n = *__self +% 1; o.put("int") } }
canon Format<Int> = FormatInt;
handler DeriveFormat<T: reflect struct(Format)>[o: Out] for Format<T> {
    tail fmt(__self: &T) { comptime for g in fields<T>() { with h = canon Format<g>[o] { h.fmt(&__self.[g]) } } }
}
struct Point: forget copy { x: Int, y: Int }
canon Format<Point> = DeriveFormat<Point>;
handler Print for Out { tail put(s: Str) { event(s) } }
fn dup<T: copy reflect struct(Format) canon(Format)>[o: Out](x: &T) -> Unit {
    let w: T = T { [T]: *x };
    with h = canon Format<T>[o] { h.fmt(&w) }
}
fn main() -> Int {
    let p = Point { x: 1, y: 2 };
    with o = Print { dup<Point>[o](&p) };
    0
}

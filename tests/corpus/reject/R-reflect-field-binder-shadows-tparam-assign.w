// corpus.md §5.W.17 R-reflect-field-binder-shadows-tparam-assign ❌ W-Name: a field binder named like the type parameter it ranges over (`for f in fields<f>()`) captures `__self: &f`, written outside the loop, so `__self = &__self.[f]` typed as a store of the struct; unchecked, the next `.[f]` applies to a field
// Decision 9730 (hole, found by mutation: mutant 39987 of seed 1, `write-insert`, on the fixed set of round r9200's merge): a type is its spelling, so inside the loop the `f` of `__self`'s declared type read the binder; W-Name clause 5 refuses the binder. This case was A-reflect-field-binder-shadows-tparam-drops (decision 5417) and keeps its regression: with `Self_: drops {}` the check still reads the shadowing binder's drop row after the W-Name.
//~ ERROR W-Name @11
//~ UNCHECKED ill-formed
effect Out { tail op put(s: Str) -> Unit; }
effect Format<Self_: drops {}> { tail op fmt(__self: &Self_) -> Unit row { Out }; }
handler FormatInt[o: Out] for Format<Int> { tail fmt(__self: &Int) { o.put("int") } }
canon Format<Int> = FormatInt;
handler DeriveFormat<f: reflect struct(Format)>[o: Out] for Format<f> {
    tail fmt(__self: &f) {
        comptime for f in fields<f>() { o.put(f.name); with h = canon Format<f>[o] { __self = &__self.[f]; h.fmt(&__self.[f]) } }
    }
}
struct Point: forget copy { x: Int, y: Int }
canon Format<Point> = DeriveFormat<Point>;
handler Print for Out { tail put(s: Str) { event(s) } }
fn main() -> Int {
    let p = Point { x: 1, y: 2 };
    with o = Print { with h = canon Format<Point>[o] { h.fmt(&p) } };
    0
}

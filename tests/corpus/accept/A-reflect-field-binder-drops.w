// corpus.md §5.W.17 A-reflect-field-binder-drops ✅ W-FieldLoop, R-TypeBound: R-reflect-field-binder-shadows-tparam-assign's loop without the assignment and with the binder named `g`, shadowing nothing
// Decision 5417: the run the shadowing loop had before decision 9730 refused its binder (W-Name clause 5). Trace `x, int, y, int`, value 0.
//~ OUTCOME value 0
//~ TRACE x, int, y, int
effect Out { tail op put(s: Str) -> Unit; }
effect Format<Self_: drops {}> { tail op fmt(__self: &Self_) -> Unit row { Out }; }
handler FormatInt[o: Out] for Format<Int> { tail fmt(__self: &Int) { o.put("int") } }
canon Format<Int> = FormatInt;
handler DeriveFormat<f: reflect struct(Format)>[o: Out] for Format<f> {
    tail fmt(__self: &f) {
        comptime for g in fields<f>() { o.put(g.name); with h = canon Format<g>[o] { h.fmt(&__self.[g]) } }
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

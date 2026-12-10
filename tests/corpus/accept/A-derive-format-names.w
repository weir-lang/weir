// corpus.md §5.W.17 A-derive-format-names ✅ R-Canon, W-FieldLoop: a derived `Format` emits the type's name and each field's name and value

// `Format`'s row is `{ Out }`, so `canon Format<f>[o]` supplies the installation's `Out` capability to each field's handler. `type_name<T>()` and `f.name` are constants of the declaration. Core W has no string building, so `Print` emits each piece as an event (decision 506): trace `Point, x, 1, y, 2`.
// --- shared setup ---
effect Out { tail op put_str(s: Str) -> Unit; tail op put_int(n: Int) -> Unit; }
effect Format<Self_> { tail op fmt(__self: &Self_) -> Unit row { Out }; }
handler FormatInt[o: Out] for Format<Int> { tail fmt(__self: &Int) { o.put_int(*__self) } }
canon Format<Int> = FormatInt;
handler DeriveFormat<T: reflect struct(Format)>[o: Out] for Format<T> {
    tail fmt(__self: &T) {
        o.put_str(type_name<T>());
        comptime for f in fields<T>() {
            o.put_str(f.name);
            with h = canon Format<f>[o] { h.fmt(&__self.[f]) }
        }
    }
}
handler Print for Out {
    tail put_str(s: Str) { event(s) }
    tail put_int(n: Int) { if n == 1 { event("1") } else { if n == 2 { event("2") } else { event("?") } } }
}
struct Point: forget copy { x: Int, y: Int }
canon Format<Point> = DeriveFormat<Point>;
// --- case ---
//~ OUTCOME value ()
//~ TRACE Point, x, 1, y, 2
fn main() -> Unit {
    let p = Point { x: 1, y: 2 };
    with o = Print { with h = canon Format<Point>[o] { h.fmt(&p) } }
}
//| trait Format { fn fmt(&self) with Out; }
//| impl DeriveFormat<T: reflect struct(Format)> Format for T {
//|     fn fmt(&self) with Out {
//|         Out.put_str(type_name::<T>());
//|         comptime for f in fields::<T>() { Out.put_str(f.name); self.[f].fmt() }
//|     }
//| }
//| struct Point: copy { x: Int, y: Int }
//| impl Format for Point = DeriveFormat;
//| fn main() { let p = Point { x: 1, y: 2 }; with Print { p.fmt() } }

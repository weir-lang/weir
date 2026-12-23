// corpus.md §5.W.17 A-variant-named-payload ✅ W-FieldLoop: a payload field that is declared with a name is reflected by it, and is otherwise positional

// `Rect(w: Int, h: Int)` names its fields: `f.name` is `w`, then `h` (W-FieldLoop clause 1), where a payload without names gives positions. The variant is still built and matched by position. Trace `Rect, w, h, Dot`.
// --- shared setup ---
effect Show<Self_> { tail op show(__self: &Self_) -> Unit; }
handler DeriveShow<T: reflect(Show)> for Show<T> {
    tail show(__self: &T) {
        comptime for v in variants<T>() {
            match &*__self {
                [v](p) => {
                    event(v.name);
                    comptime for f in v.fields() { event(f.name) }
                },
                _ => (),
            }
        }
    }
}
handler ShowInt for Show<Int> { tail show(__self: &Int) { () } }
canon Show<Int> = ShowInt;
enum Shape: forget copy { Dot, Rect(w: Int, h: Int) }
canon Show<Shape> = DeriveShow<Shape>;
// --- case ---
//~ OUTCOME value 6
//~ TRACE Rect, w, h, Dot
fn main() -> Int {
    let s = Rect(2, 3);
    let d = Dot;
    with h = canon Show<Shape> { h.show(&s); h.show(&d) };
    match s { Rect(a, b) => a *% b, Dot => 0 }
}

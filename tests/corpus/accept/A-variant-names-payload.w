// corpus.md §5.W.17 A-variant-names-payload ✅ W-FieldLoop: variant names and indices, and an enum payload field's name is its position

// `Shape`'s variants are reflected in order; `v.name` is the variant's name, and a payload field's `f.name` is its position in decimal (decision 507). `match &*__self { [v](p) => … }` takes the arm only for the variant `*__self` holds (W-FieldLoop clause 6), so `Rect(2, 3)` prints its name and two payload positions. Trace `Rect, 0, 1`.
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
enum Shape: forget copy { Dot, Rect(Int, Int) }
canon Show<Shape> = DeriveShow<Shape>;
// --- case ---
//~ OUTCOME value ()
//~ TRACE Rect, 0, 1
fn main() -> Unit {
    let s = Rect(2, 3);
    with h = canon Show<Shape> { h.show(&s) }
}

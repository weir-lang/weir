// corpus.md §5.W.17 A-variant-struct-one-variant ✅ W-FieldLoop: a struct reflects as one variant named as the struct

// `variants<Point>()` has one variant, named `Point` with index 0, and `match &p { [v] => … }` always takes its arm for a struct (W-FieldLoop clause 6). Trace `Point, 0`.
// --- shared setup ---
struct Point: forget copy { x: Int, y: Int }
// --- case ---
//~ OUTCOME value ()
//~ TRACE Point, 0
fn main() -> Unit {
    let p = Point { x: 1, y: 2 };
    comptime for v in variants<Point>() {
        match &p {
            [v] => { event(v.name); if v.index == 0usize { event("0") } else { event("?") } },
            _ => event("other"),
        }
    }
}

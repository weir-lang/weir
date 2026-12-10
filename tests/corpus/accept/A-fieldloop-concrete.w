// corpus.md §5.W.17 A-fieldloop-concrete ✅ W-FieldLoop: a field loop over a concrete struct in a plain function reads names and indices

// `fields<Point>()` needs no `reflect` bound when the struct is written (W-FieldLoop clause 1); `f.name` and `f.index` are the declaration's. Trace `x, 0, y, 1`.
// --- shared setup ---
struct Point: forget copy { x: Int, y: Int }
// --- case ---
//~ OUTCOME value ()
//~ TRACE x, 0, y, 1
fn main() -> Unit {
    comptime for f in fields<Point>() {
        event(f.name);
        if f.index == 0usize { event("0") } else { event("1") }
    }
}

// corpus.md §5.K.34 A-fieldloop-nested-outer-binder ✅ W-FieldLoop: an inner field loop reads the outer loop's binder
// `f.name` inside the loop over `g` names the outer field. Trace `x, x, y, y`. (kills `src/interp/env.rs:75:30: replace match guard *x == name with true in refl`: the innermost binder `g` would answer)
//~ OUTCOME value ()
//~ TRACE x, x, y, y
struct Point: forget copy { x: Int, y: Int }
fn main() -> Unit {
    comptime for f in fields<Point>() {
        comptime for g in fields<Point>() { event(f.name) }
    }
}

// corpus.md §5.W.17 A-fieldloop-break ✅ W-FieldLoop: `break` and `continue` in a field loop target it

// An unlabelled `continue` ends the iteration and `break` the loop (W-FieldLoop clause 3): the loop skips `y` and stops before `z`. Trace `x, w`.
// --- shared setup ---
struct Q: forget copy { x: Int, y: Int, w: Int, z: Int }
// --- case ---
//~ OUTCOME value ()
//~ TRACE x, w
fn main() -> Unit {
    comptime for f in fields<Q>() {
        if f.index == 1usize { continue } else { () };
        if f.index == 3usize { break } else { () };
        event(f.name)
    }
}

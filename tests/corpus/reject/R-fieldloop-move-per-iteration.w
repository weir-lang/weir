// corpus.md §5.W.17 R-fieldloop-move-per-iteration ❌ W-Move

// One iteration's check is every iteration's: the flow at an iteration's end must equal its start (W-FieldLoop clause 3), so destroying `g`, declared before the loop, in the body moves it again in the next iteration. Static only.
// --- shared setup ---
struct G: destruct { n: Int } drop { event("g") }
struct Q: forget copy { x: Int, y: Int }
// --- case ---
//~ ERROR W-Move @11
fn main() -> Unit {
    let g = G { n: 0 };
    comptime for f in fields<Q>() { destroy g; }
}

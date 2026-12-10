// corpus.md §5.W.13 A-closure-store-into-capture ✅ W-ClosureBorrow: a closure stores its argument into a captured struct
// The store is in the summary: at `keep(&y)` the capture `best` gains `y`, which outlives it.
//~ OUTCOME value 9
struct Best: forget { r: &Int }
fn main() -> Int {
    let x = 3;
    let y = 9;
    let best = Best { r: &x };
    let keep = |c: &Int| -> Unit { if *best.r < *c { best.r = c; } else { () } };
    keep(&y);
    *best.r
}

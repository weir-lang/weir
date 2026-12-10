// corpus.md §5.L.2 R-closure-moves-ended-capture ❌ W-Move, R-Escape

// `f` outlives `p` and consumes it when called: a move out of a local whose scope ended (borrow-liveness monitor).
//~ ERROR R-Escape @9
//~ ERROR W-Move @9
//~ UNCHECKED violation borrow-liveness
struct P: forget { x: Int }
fn main() -> Unit {
    let f = { let p = P { x: 1 }; || -> Unit { forget p } };
    f()
}
//| let f = { let p = P { x: 1 }; || { forget p } }; f()

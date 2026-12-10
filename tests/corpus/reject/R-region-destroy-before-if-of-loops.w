// corpus.md §5.O.3 R-region-destroy-before-if-of-loops ❌ R-Escape: R-region-destroy-before-endless-loop with an `if` whose arms are each a `loop` no `break` leaves
// Decision 3667 (hole, found by review during the R-Escape simplification attempt, decision 3660). Each arm's path dies at its `loop`, which now runs the dying-path check there; the `if`, of type `!`, ends a path already dead. Region-liveness monitor.
//~ ERROR R-Escape @10
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = with a { new[a.alloc] P { x: 1 } };
    destroy a;
    if coin() { loop { event("x") } } else { loop {} }
}

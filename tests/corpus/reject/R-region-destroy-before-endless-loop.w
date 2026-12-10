// corpus.md §5.O.3 R-region-destroy-before-endless-loop ❌ R-Escape: `destroy a` releases region `a` while `b: Box[a] P` is still owed, and the path then runs a `loop` no `break` leaves
// Decision 3667 (hole, found by review during the R-Escape simplification attempt, decision 3660). `check_loop` marked the path dead after a `loop` no `break` leaves without the dying-path check (`path_dies`, R-Escape clause 13), and `check_expr_full`'s `path_dies` for the loop's `!` then returned at once on the dead flow: no later use or scope end judges `b`, released with its region. As R-region-destroy-before-halt, with an endless `loop` for `pr.abort()`. Region-liveness monitor.
//~ ERROR R-Escape @10
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = with a { new[a.alloc] P { x: 1 } };
    destroy a;
    loop { event("spin") };
    0
}

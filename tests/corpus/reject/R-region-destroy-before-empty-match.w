// corpus.md §5.O.3 R-region-destroy-before-empty-match ❌ R-Escape: `destroy a` releases region `a` while `b: Box[a] P` is still owed, and the path then ends in an empty `match` on a call that never returns
// Decision 3667 (hole, found by review during the R-Escape simplification attempt, decision 3660). An empty `match` marked its path dead without the dying-path check (`path_dies`, R-Escape clause 13), the same cause as R-region-destroy-before-endless-loop; `never()` has type `Void`, not `!`, so its call does not end the path. Region-liveness monitor.
//~ ERROR R-Escape @12
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
enum Void: forget {}
fn never() -> Void { loop {} }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = with a { new[a.alloc] P { x: 1 } };
    destroy a;
    match never() {}
}

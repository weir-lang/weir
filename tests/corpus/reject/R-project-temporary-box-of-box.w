// corpus.md §5.K.203 R-project-temporary-box-of-box ❌ W-ExplicitDrop clause 4: a field projected out of a temporary box holding a box auto-dereferences both, and drops both boxes without `destroy`, as out of a single box (hole, decision 6630)
// `x` is read through two boxes, as `(**t).x`, out of the temporary `new[al] (new[al] G { x: 7 })`: both boxes are dropped where no `destroy` reaches them, so neither block is freed (explicit-drop monitor). Before, the checker's projection out of a temporary recognised one box over a struct only, accepted this, and the interpreter's projection did not dereference the outer box, so the run ended ill-formed.
//~ ERROR W-ExplicitDrop @7
//~ UNCHECKED violation explicit-drop
struct G: forget { x: Int }
fn main[al: Alloc]() -> Int {
    (new[al] (new[al] G { x: 7 })).x
}

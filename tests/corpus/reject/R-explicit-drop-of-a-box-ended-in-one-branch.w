// corpus.md §5.K.208 R-explicit-drop-of-a-box-ended-in-one-branch ❌ W-ExplicitDrop: `b` is destroyed in one branch only, so it is owned on one path at the join; the box assigned after it is never destroyed
// Found by breaking the self-hosted check: with a mutant of `joins` (flow.weir) it told otherwise, and no other case showed it.
//~ ERROR W-ExplicitDrop @9
//~ ERROR W-ExplicitDrop @10
//~ UNCHECKED violation explicit-drop
struct Ast: forget { n: Int }
fn main[alloc: Alloc]() -> Int {
    let k = 1;
    let b = new[alloc] Ast { n: 1 };
    if true { destroy b; } else {};
    b = new[alloc] Ast { n: k };
    0
}

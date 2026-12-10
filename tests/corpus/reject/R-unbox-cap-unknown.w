// corpus.md §5.D R-unbox-cap-unknown ❌ W-Name: `unbox[caps](b)` resolves its capabilities as `destroy[caps]` does, so one not in scope is W-Name

// The block is released through the capabilities `unbox` is given before those in scope (R-DropRow clause 9); `nosuch` names none. Found by the mutation triage of `check_unbox` (decision 9690): resolving no written capability accepted the program.
//~ ERROR W-Name @9
//~ UNCHECKED ill-formed
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let b = new[al] P { x: 1 };
    let p = unbox[nosuch](b);
    p.x
}

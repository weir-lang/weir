// corpus.md §5.L.3 R-guard-reinit-leaves-owed ❌ W-ExplicitDrop: a guard destroys a box and re-initialises its local, so the abort ends a value nothing destroys
// The guard names `b` and destroys it, then stores a new box in it: it consumes nothing of what it found, so `b` is unguarded at the throw (R-Edge clause 3), and the abort path ends `b` owned whichever way it is judged, at the point or where the path ends it (decision 2880's parked kernel). A judgement by what the guard names would accept it. Unchecked, the second box leaks.
//~ ERROR W-ExplicitDrop @9
//~ UNCHECKED violation explicit-drop
struct P: forget { x: Int }
fn main[al: Alloc, f: Free, t: Throw]() -> Int {
    let b = new[al] P { x: 1 };
    if coin() {
        t.throw("m") on_abort {
            destroy b;
            b = new[al] P { x: 2 };
        }
    } else { () };
    destroy b;
    0
}

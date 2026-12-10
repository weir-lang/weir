// corpus.md §5.O.3 R-forget-struct-box-handler-state ❌ W-ExplicitDrop

// As R-forget-struct-box-dropped, with `w: W[_]`, its box on the heap, as the state of a handler that has no `finally` to destroy it. Explicit-drop monitor (the end-of-run sweep; with the box in an arena, region-liveness).
//~ ERROR W-ExplicitDrop @9
//~ UNCHECKED violation explicit-drop
struct P: forget { x: Int }
struct W: forget { b: Box[home] P }
effect Nop { tail op nop() -> Unit; }
handler H(w: W[_]) for Nop { tail nop() { () } }
fn main[al: Alloc]() -> Int {
    with h = H(W { b: new[al] P { x: 1 } }) { h.nop() };
    1
}

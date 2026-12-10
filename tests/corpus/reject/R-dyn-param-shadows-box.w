// corpus.md §5.W.18 R-dyn-param-shadows-box ❌ W-ExplicitDrop: a `dyn` literal's parameter shadows a box, which it does not capture
// A `dyn` closure's captures are the names `dyn_capture_names` gives, the set the run boxes: the literal's parameter `f` shadows the outer box `f`, so the box is not moved in and its scope ends undestroyed (decision 737). Before, the checker took every name the body uses for a capture, moved the outer box into the new one, and accepted the program; the run left it owned (explicit-drop monitor).
//~ ERROR W-ExplicitDrop @6
//~ UNCHECKED violation explicit-drop
fn main[al: Alloc]() -> Int {
    let f = dyn[al] |x: Int| -> Int { x };
    let f = dyn[al] |f: Int| -> Int { f };
    destroy f;
    0
}

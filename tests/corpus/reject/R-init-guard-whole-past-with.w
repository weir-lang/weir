// corpus.md §5.W.8 R-init-guard-whole-past-with ❌ W-ExplicitDrop: an `on_abort` block initialises an outer local with a box on an abort that crosses a `with` and then ends it
// `b` is uninitialised at the throw, whose abort to `main`'s caller runs the guard inside `Catch`'s `with`, then `Catch`'s exit, then ends `b` past the `with` (R-Edge clause 5): `b` ends holding the box the guard allocated, which nothing destroys (W-ExplicitDrop clause 2). The scope end that judges `b` is not the one after the guard, so it judges what was uninitialised where the abort was taken (`Unwinding::uninit`). Run unchecked, the box leaks (decision 837).
//~ ERROR W-ExplicitDrop @11
//~ UNCHECKED violation explicit-drop
struct P: forget { x: Int }
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
fn main[al: Alloc, f: Free, t: Throw]() -> Int {
    let b: Box[heap] P = uninit;
    with c = Catch {
        if coin() {
            t.throw("m") on_abort {
                b = new[al] P { x: 1 };
            }
        } else { () }
    };
    b = new[al] P { x: 2 };
    destroy b;
    0
}

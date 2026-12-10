// corpus.md §5.W.8 A-init-guard-complete-destroy ✅ R-Init: R-init-guard-complete-abort's neighbour: the `on_abort` block completes the partly initialised local and destroys it
// The guard sets `s.b` and then destroys `s`, initialised whole by then: the abort path ends `s` moved, and the normal path completes it and destroys it (R-Init clauses 1 and 4, W-ExplicitDrop clause 2; decision 837).
//~ OUTCOMES value 0 | unwind "m"
struct P: forget { x: Int }
struct S: destruct { a: Box[heap] P, b: Int }
fn main[al: Alloc, f: Free, t: Throw]() -> Int {
    let s: S = uninit;
    s.a = new[al] P { x: 1 };
    if coin() {
        t.throw("m") on_abort {
            s.b = 7;
            destroy s;
        }
    } else { () };
    s.b = 2;
    destroy s;
    0
}

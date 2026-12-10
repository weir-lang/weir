// corpus.md §5.W.8 A-init-guard-complete-outer-destroy ✅ R-Init: R-init-guard-complete-abort's neighbour: a guard inside a `with` completes the local, and an outer guard the same abort crosses past the `with` destroys it
// The abort to `main`'s caller runs the inner guard, which completes `s`, then `Catch`'s exit, then the outer guard, which destroys the `s` the inner one completed: each guard is checked on the state the abort reaches it in (R-Edge clause 4), so `s` ends moved, and the scope end past the `with` finds nothing to judge (decision 837).
//~ OUTCOMES value 0 | unwind "m"
struct P: forget { x: Int }
struct S: destruct { a: Box[heap] P, b: Int }
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
fn main[al: Alloc, f: Free, t: Throw]() -> Int {
    let s: S = uninit;
    s.a = new[al] P { x: 1 };
    {
        with c = Catch {
            if coin() {
                t.throw("m") on_abort {
                    s.b = 7;
                }
            } else { () }
        }
    } on_abort {
        destroy s;
    };
    s.b = 2;
    destroy s;
    0
}

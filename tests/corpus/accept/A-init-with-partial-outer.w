// corpus.md §5.W.8 A-init-with-partial-outer ✅ R-Init: a `with` whose abort lands while an outer local is partly initialised keeps its fields set on the abort path, so the join agrees and the local is completed and destroyed after it (`value 0`)
// The abort path's state keeps `uninit` (Flow::fork), so both paths have `d.g` set where they join. Kills edges.rs edge_check's `l.level > t` as `>=` (the abort at the `with` must not be checked as unwinding the outer local `d`, which lives outside it).
//~ OUTCOME value 0
struct G: destruct { v: Int } drop { event("g") }
struct D: destruct { x: Int, g: G }
effect Try { fallible op get() -> Int; }
handler Give for Try { fallible get() { abort(0) } }
fn main() -> Int {
    let d: D = uninit;
    d.g = G { v: 2 };
    let v = with h = Give {
        h.get()
    };
    d.x = 1;
    destroy d;
    v
}

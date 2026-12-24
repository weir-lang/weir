// corpus.md §5.K.29 R-init-out-abort-partial ❌ R-Bound: an abort while an `&out` parameter is partly initialised with a field that needs destruction
// The abort leaves `*p` with `g` set and `x` unset, so no guard can name it: R-Init at the throw (edges.rs edge_check, the `out_refs` clause), blamed on the abort (decision 16323), so `init` asks for `t.throw: terminal`, which the root's `Throw` is not. The caller's `d` is unset on that abort path, so it owes nothing there.
//~ ERROR R-Bound @9
struct G: destruct { v: Int } drop { event("g") }
struct D: destruct { x: Int, g: G }
fn init[t: Throw](p: &out D) -> Unit { p.g = G { v: 2 }; if coin() { t.throw("m") } else { () }; p.x = 1; }
fn main[t: Throw]() -> Int {
    let d: D = uninit;
    init[t](&mut d);
    destroy d;
    0
}

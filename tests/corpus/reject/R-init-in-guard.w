// corpus.md §5.W.8 R-init-in-guard ❌ R-Bound: an `on_abort` block completes an `&out` parameter on an abort that leaves the function
// The guard runs on the abort path before it leaves `init`, so `*p` leaves holding a `G` the caller takes as unset: R-Init at the abort point, on the state after the guard ran (R-Init clause 4, decision 733; the guard's own write was R-Init before, by a ban on initialising in a guard, decision 427), blamed on the abort (decision 16323), so `init` asks for `t.throw: terminal`, which the root's `Throw` is not. Run unchecked, `d` is still owned at the end.
//~ ERROR R-Bound @23
//~ UNCHECKED violation explicit-drop
struct G: destruct {
    v: Int,
} drop { event("g") }

struct D: destruct {
    x: Int,
    g: G,
}

fn init[t: Throw](p: &out D) -> Unit {
    p.x = 1;
    t.throw("m") on_abort {
        p.g = G { v: 2 };
    };
}

fn main[t: Throw]() -> Int {
    let d: D = uninit;
    init[t](&mut d);
    destroy d;
    0
}

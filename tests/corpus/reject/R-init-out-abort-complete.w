// corpus.md §5.W.8 R-init-out-abort-complete ❌ R-Bound: an abort after an `&out` parameter is fully initialised with a value that needs destruction
// The caller takes `*p` as unset on an abort path, so a complete `D` there would never be destroyed: R-Init at the throw (mutation fuzzer, decision 427), blamed on the abort (decision 16323), so `init` asks for `t.throw: terminal`, which the root's `Throw` is not. Run unchecked, `d` is still owned at the end.
//~ ERROR R-Bound @22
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
    p.g = G { v: 2 };
    t.throw("m");
}

fn main[t: Throw]() -> Int {
    let d: D = uninit;
    init[t](&mut d);
    destroy d;
    0
}

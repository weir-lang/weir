// corpus.md §5.W.8 R-init-guard-out-join ❌ R-Init: an `on_abort` block sets an `&out` field on the abort path only, which joins the normal path at the `with`
// `may[t](b)` aborts or returns: the guard sets `p.g` on the abort path, the normal path leaves it unset, and the two meet at the `with` (R-Init clause 3); the join keeps the fields both set, so `init` returns with `*p` not initialised on every path (clause 5). Run unchecked, `p.g = G { v: 3 }` writes over the guard's `G` (decision 733).
//~ ERROR R-Init @21
//~ ERROR R-Init @27
//~ UNCHECKED violation explicit-drop
struct G: destruct {
    v: Int,
} drop { event("g") }

struct D: destruct {
    x: Int,
    g: G,
}

handler Catch for Throw { raise throw(m: Str) { event("caught") } }

fn may[t: Throw](b: Bool) -> Unit { if b { t.throw("m") } else { () } }

fn init(p: &out D, b: Bool) -> Unit {
    p.x = 1;
    with t = Catch {
        { may[t](b) } on_abort {
            p.g = G { v: 2 };
        }
    };
    p.g = G { v: 3 };
}

fn main() -> Int {
    let d: D = uninit;
    init(&mut d, coin());
    destroy d;
    0
}

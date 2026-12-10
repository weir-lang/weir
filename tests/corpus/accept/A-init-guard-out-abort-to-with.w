// corpus.md §5.W.8 A-init-guard-out-abort-to-with ✅ R-Init: an `on_abort` block completes an `&out` parameter on an abort that ends at a `with` inside the function
// The throw's only path is the abort to `Catch`'s `with`, on which the guard sets `p.g`: the path carries `*p` initialised to the `with`, and `init` returns with it set (R-Init clauses 4 and 5, decision 733). Trace `caught, g`.
//~ OUTCOME value 2
//~ TRACE caught, g
struct G: destruct {
    v: Int,
} drop { event("g") }

struct D: destruct {
    x: Int,
    g: G,
}

handler Catch for Throw { raise throw(m: Str) { event("caught") } }

fn init(p: &out D) -> Unit {
    p.x = 1;
    with t = Catch {
        { t.throw("m") } on_abort {
            p.g = G { v: 2 };
        }
    };
}

fn main() -> Int {
    let d: D = uninit;
    init(&mut d);
    let v = d.g.v;
    destroy d;
    v
}

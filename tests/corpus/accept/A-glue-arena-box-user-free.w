// corpus.md §5.K.168 A-glue-arena-box-user-free ✅ A-glue-body-home-box-arena through a user `Free`: a glue's and a function's `destroy[f] b` of a box an op made in an arena, `f` a user `Free` over the arena's `free`, performs no op, since the arena owns the box's storage
// Decision 38xx (generated seed 2096). The box's region is the arena's, which its owner frees (R-DropRow clause 15, R-Owner), so neither runtime runs `T.free` there; natively, a glue or callee that binds no arena saw only `f` serving the region and freed through it.
//~ OUTCOME value 7
//~ TRACE glue, fn, out
struct V: forget { n: Int }
effect Mk { tail op mk() -> Box[_] V; }
handler HM[a: Alloc] for Mk region a { tail mk() { new[a] V { n: 1 } } }
handler T[up: Free] for Free region up { tail free(p: Mem[_]) { event("T"); up.free(p) } }
struct G: destruct { n: Int } drop[m: Mk, f: Free] { let b = m.mk(); event("glue"); destroy[f] b }
fn g[m: Mk, f: Free]() -> Unit { let b = m.mk(); event("fn"); destroy[f] b }
fn main[alloc: Alloc]() -> Int {
    let ar = arena[alloc]();
    with ar {
        with hm = HM[ar.alloc] {
            with t = T[ar.free] {
                let gv = G { n: 5 };
                destroy gv;
                g[hm, t]()
            }
        }
    };
    destroy ar;
    event("out");
    7
}

// corpus.md §5.R R-bound-par-branch-runs-a-foreign-handler-its-link-declares-blocked ❌ R-Bound: each branch of a `par` performs on `p`, which the root supplies by the `link` handler of `Get`, declared for one thread at a time
//~ ERROR R-Bound @13
//~ UNCHECKED violation migration
effect Get { tail op get() -> Int; }
extern "C" fn c_get() -> Int with {block} link "c_get";
handler GetLib for Get link { tail get() { c_get() } }
handler GetSim for Get model { tail get() { 4 } }
fn ex_get[g: Get]() -> Int { g.get() }
effect E { tail op run() -> Int; }
handler C[th: Threads, p: Get] for E shared cross {
    tail run() { par[th] i in 0..2 { let v = ex_get[p](); () }; 1 }
}
fn main[p: Get, th: Threads]() -> Int { with c = C[th, p] { c.run() } }

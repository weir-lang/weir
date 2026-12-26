// A `par` whose branches throw only to handlers inside them (R-Par clause 9) runs as the
// interpreter does, and an unwind a branch hands back to the `par` halts through
// `weir_rt_par_escape`, as the interpreter's `K::ParBranch` does, instead of reaching an
// enclosing `with`.
// Replaces tests/native.rs `par_branch_abort_halts`.
// corpus.md §5.R.8 A-par-branch-throw-caught-inside ✅ R-par-branch-throw-outside's fix: each branch installs the handler it throws through
// R-Par clause 9 (decision 6171): the abort ends at the branch's own `with`.
//~ OUTCOME value 0
//~ EVERY value 0
effect E { tail op get() -> Int; }
handler Fail for Throw<Int> { raise throw(e: Int) { event("caught"); e } }
handler C[th: Threads] for E shared cross {
    tail get() { 0 }
    finally {
        par[th] i in 0..4 {
            let r = with t = Fail { if i == 2 { t.throw(i) } else { 0 } };
            ()
        }
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.get() } }

//> outcome: value 0
//> trace: caught

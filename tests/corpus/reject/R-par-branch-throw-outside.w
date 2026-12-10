// corpus.md §5.R.8 R-par-branch-throw-outside ❌ R-Par: a `par` branch throws through a handler installed outside the `par`
// R-Par clause 9 (decision 6171): a branch is a thread, whose stack holds no frame of `Fail`'s `with`; the unchecked run halts ("abort `throw` escaped a `par` branch"), and native code, which returned the branch's unwind to the `with`, now halts too.
//~ ERROR R-Par @10
effect E { tail op get() -> Int; }
handler Fail for Throw<Int> { raise throw(e: Int) { e } }
handler C[th: Threads] for E shared cross {
    tail get() { 0 }
    finally {
        let r = with t = Fail {
            par[th] i in 0..4 { if i == 2 { t.throw(i) } else { () } };
            0
        };
        ()
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.get() } }

// corpus.md §5.K.66 A-loop-sibling-warm-site ✅ R-Loan: two sibling loops inside an outer loop, entered with the same locals, each start from their own previous run
// The first re-points `x` at `a`; the second, on the other branch, writes `a` while `x` still borrows only `b`. A loop's warm start (decision 564) is the run of the same loop in the enclosing loop's previous pass, found by its site (`LoopSite`, by `BlockId` since decision 743): were the two loops one site, the second would start from the first's fixpoint, where `x` borrows `a`, and report R-Loan at `*x`. Killed `loop_site -> Default::default()` in decision 743's mutation pass.
//~ OUTCOMES value 0 | value 1
fn main() -> Int {
    let a = 0;
    let b = 0;
    let n = 0;
    let x = &b;
    loop {
        if coin() {
            loop {
                if n == 2 { break } else { () };
                n = n +% 1;
                x = &a;
            };
            break 1
        } else {
            loop {
                if n == 2 { break } else { () };
                n = n +% 1;
                a = 1;
                let y = *x;
                ()
            };
            break 0
        }
    }
}

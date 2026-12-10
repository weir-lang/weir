// corpus.md §5.L.4 R-loop-reinit-generation-block ❌ R-Escape, R-Loan
// `m = m` re-initialises `m`, so `r` depends on an earlier value of `m` (decision 73's generation node), which ends with the loop iteration that declared `m`; the block end checks only `m`, and the back edge dropped the node, so the next iteration read through `r` (decision 299; found by mutation, class K6).
//~ ERROR R-Loan @12
//~ ERROR R-Escape @15
//~ UNCHECKED violation borrow-liveness
struct B: forget { v: Int }
fn main[t: Throw]() -> Int {
    let x = B { v: 1 };
    let r = &x;
    let i = 0;
    loop {
        let k = r.v;
        let m = x;
        x = B { v: m.v };
        r = &m;
        { m = m; () };
        i = i +% 1;
        if i == 3 { t.throw("done") } else { () };
    }
}

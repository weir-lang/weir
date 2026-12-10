// corpus.md §5.L.4 A-loop-reinit-generation-reborrow ✅ As R-loop-reinit-generation-block, `r` re-borrowing `x` before the iteration ends
// `r` depends only on `x` at the back edge (decision 299; `unwind "done"`).
//~ OUTCOME unwind "done"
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
        r = &x;
        i = i +% 1;
        if i == 3 { t.throw("done") } else { () };
    }
}

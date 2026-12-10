// corpus.md §5.K.22 R-loop-generation-beside-block-escape ❌ R-Escape, R-Loan
// R-loop-reinit-generation-block with a second holder: `s`'s borrow of `y` is reported where `y`'s block ends, which does not excuse `r`, whose earlier value of `m` has no block (decision 299). Borrow-liveness monitor.
//~ ERROR R-Loan @14
//~ ERROR R-Escape @17
//~ ERROR R-Escape @19
//~ UNCHECKED violation borrow-liveness
struct B: forget { v: Int }
fn main[t: Throw]() -> Int {
    let x = B { v: 1 };
    let r = &x;
    let s = &x;
    let i = 0;
    loop {
        let k = r.v +% s.v;
        let m = x;
        x = B { v: m.v };
        r = &m;
        { m = m; () };
        { let y = B { v: 2 }; s = &y; () };
        i = i +% 1;
        if i == 3 { t.throw("done") } else { () };
    }
}

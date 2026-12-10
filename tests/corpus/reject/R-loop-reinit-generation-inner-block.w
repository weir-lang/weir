// corpus.md §5.L.4 R-loop-reinit-generation-inner-block ❌ R-Escape, R-Loan
// As R-loop-reinit-generation-block with the borrow and the re-initialisation in an inner block (decision 299).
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
        { r = &m; m = m; () };
        i = i +% 1;
        if i == 3 { t.throw("done") } else { () };
    }
}

// corpus.md §5.L.4 R-loop-variant-generation ❌ R-Escape, R-Loan
// A payload borrow of `e`, declared in the loop, outlives its iteration through `r` once `e` is moved and re-initialised: `r` depends on an earlier value of `e` and on its replaced variant, nodes the iteration made (decision 299).
//~ ERROR R-Loan @13
//~ ERROR R-Escape @17
//~ UNCHECKED violation borrow-liveness
struct B: forget { v: Int }
enum Opt: forget { Full(B), Empty }
fn main[t: Throw]() -> Int {
    let x = B { v: 1 };
    let r = &x;
    let i = 0;
    loop {
        let k = r.v;
        i = i +% 1;
        if i == 3 { t.throw("done") } else { () };
        let e = Full(B { v: 2 });
        match &e { Full(p) => { r = p }, Empty => () };
        let e2 = e;
        e = Empty;
    }
}

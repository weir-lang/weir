// corpus.md §5.L.3 R-loop-nested-origin-backedge ❌ R-Loan

// The inner loop's run in the outer loop's second pass starts from the fixpoint its first run reached (decision 564) and still gets the borrow the outer back edge adds: there `r` borrows `y`, which the inner loop moves into `t` before reading through `r` (object-liveness monitor).
//~ ERROR R-Loan @14
//~ UNCHECKED violation object-liveness
struct G: forget { v: Int }
fn main() -> Int {
    let x = G { v: 1 };
    let y = G { v: 2 };
    let r = &x;
    loop {
        loop {
            let t = y;
            let k = r.v;
            y = t;
            if k == 1 { break } else { () }
        };
        r = &y;
    }
}
//| let r = &x;
//| loop { loop { let t = y; let k = r.v; y = t; if k == 1 { break } else { () } }; r = &y; }

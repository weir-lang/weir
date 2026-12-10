// corpus.md §5.S.6 R-rc-holder-loop-match-kept ❌ R-Loan, R-ShapeStable: a `match &*c` binder kept past the pass that replaces `c` is read on the next one: the holder loan of `c` crosses the loop's back edge (decision 7824)
// The holder loan of a borrowing `match` in a loop has its node before the fixpoint (`loan_nodes`), so the next pass's read is R-Loan; the binder into an enum through the `Rc` is R-ShapeStable too. Unchecked, object-liveness reports the read.
//~ ERROR R-Loan @17
//~ ERROR R-ShapeStable @19
//~ UNCHECKED violation object-liveness
enum E: forget { A(Int), B }
fn main[al: Alloc]() -> Int {
    let c = rc[al](A(1));
    let z = 0;
    let p = &z;
    let v = 0;
    let i = 0;
    loop {
        if i >= 2 {
            break
        } else {
            v = v +% *p;
            match &*c {
                A(n) => { p = n },
                B => (),
            };
            let o = replace(&mut c, rc[al](A(2)));
            destroy[al] o;
            i = i +% 1
        }
    };
    destroy[al] c;
    v
}

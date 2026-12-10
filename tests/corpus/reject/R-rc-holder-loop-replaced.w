// corpus.md §5.S.6 R-rc-holder-loop-replaced ❌ R-Loan: a `loop` replaces `c` on each pass while `s = &*c`, taken before it, lives past it (decision 7820)
// The holder loan's node exists before the loop's fixpoint (`loan_nodes`), so its dead generation is carried by the back edge. Unchecked, object-liveness reports the read.
//~ ERROR R-Loan @18
//~ UNCHECKED violation object-liveness
fn main[al: Alloc]() -> Int {
    let c = rc[al](1);
    let s = &*c;
    let i = 0;
    loop {
        if i >= 2 {
            break
        } else {
            let o = replace(&mut c, rc[al](7));
            destroy[al] o;
            i = i +% 1
        }
    };
    let v = *s;
    destroy[al] c;
    v
}

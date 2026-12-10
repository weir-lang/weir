// corpus.md §5.S.6 A-rc-holder-borrow-via-clone ✅ value 1: `s` borrows through the clone `d` that stays, so replacing `c` ends no loan of `d` (decision 7820)
// The rewrite R-Loan clause 24 asks of a borrow through a handle that is replaced while a clone keeps the payload: borrow through the copy that stays.
//~ OUTCOME value 1
fn main[al: Alloc]() -> Int {
    let c = rc[al](1);
    let d = rc_clone(&c);
    let s = &*d;
    let o = replace(&mut c, rc[al](7));
    destroy[al] o;
    let v = *s;
    destroy[al] c;
    destroy[al] d;
    v
}
//| let d = rc_clone(&c);
//| let s = &*d;
//| let o = replace(&mut c, rc(7));

// corpus.md §5.S.6 A-rc-holder-borrow-dead-before-replace ✅ value 1: `s = &**m` is last read before `replace(m, …)` ends its holder loan, and `m`'s own loan is the one `s` was taken through (decision 7820)
//~ OUTCOME value 1
fn main[al: Alloc]() -> Int {
    let c = rc[al](1);
    let m = &mut c;
    let s = &**m;
    let v = *s;
    let o = replace(m, rc[al](7));
    destroy[al] o;
    destroy[al] c;
    v
}

// corpus.md §5.S.6 A-rc-holder-shared-path ✅ value 1: `&**r` with `r: &Rc` lends the holder `*r`, frozen behind the shared borrow, which nothing writes (decision 7820)
//~ OUTCOME value 1
fn f(r: &Rc[heap] Int) -> Int {
    let s = &**r;
    *s
}
fn main[al: Alloc]() -> Int {
    let c = rc[al](1);
    let v = f(&c);
    destroy[al] c;
    v
}

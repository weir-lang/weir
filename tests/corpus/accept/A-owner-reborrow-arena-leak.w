// corpus.md §5.K.55 A-owner-reborrow-arena-leak ✅ R-RegionRef: `leak_ref` and `alloc_ref` through `c = &b` with `b = &a` place into `a`'s arena (value 7)
// Neighbour of A-owner-reborrow-shadow-param through two shared borrows of an arena (decision 711).
//~ OUTCOME value 7
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = &a;
    let c = &b;
    let x = leak_ref(c, 3);
    let y = alloc_ref(c, 4);
    *x +% *y
}

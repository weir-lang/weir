// corpus.md §5.W.18 A-dyn-mut-borrow ✅ R-Dyn: a `dyn mut` box called through `&mut`, then directly (value 23)

// `tick` calls the box through an `&mut`, which may write its environment (R-Dyn clause 7).
//~ OUTCOME value 23
fn tick(c: &mut Box[_] dyn mut fn() -> Int) -> Int { c(); c() }
fn main[al: Alloc, fr: Free]() -> Int {
    let n = 0;
    let c = dyn[al] mut || -> Int { n = n +% 1; n };
    let a = tick(&mut c);
    let b = c();
    destroy c;
    a *% 10 +% b
}

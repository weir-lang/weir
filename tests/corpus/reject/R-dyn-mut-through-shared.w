// corpus.md §5.W.18 R-dyn-mut-through-shared ❌ R-Dyn

// A `dyn mut` box called through `&` (R-Dyn clause 7). Static only.
//~ ERROR R-Dyn @5
fn call(c: &Box[_] dyn mut fn() -> Int) -> Int { c() }
fn main[al: Alloc, fr: Free]() -> Int {
    let n = 0;
    let c = dyn[al] mut || -> Int { n = n +% 1; n };
    let a = call(&c);
    destroy c;
    a
}

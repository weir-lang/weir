// corpus.md §5.W.18 R-dyn-shared-writes ❌ R-Dyn

// A `dyn` closure without `mut` writes its capture `n`: its calls through `&` would write through a shared borrow (R-Dyn clause 3). Static only: the unchecked run writes the box's own copy.
//~ ERROR R-Dyn @7
fn main[al: Alloc, fr: Free]() -> Int {
    let n = 0;
    let c = dyn[al] || -> Int { n = n +% 1; n };
    let a = c();
    destroy c;
    a
}

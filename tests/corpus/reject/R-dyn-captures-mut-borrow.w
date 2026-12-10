// corpus.md §5.W.18 R-dyn-captures-mut-borrow ❌ R-Dyn

// A `dyn` closure may not capture an `&mut` (R-Dyn clause 3): a box called later, anywhere, would write through a loan the code it was made in still tracks. Static only.
//~ ERROR R-Dyn @8
fn main[al: Alloc, fr: Free]() -> Int {
    let n = 0;
    let r = &mut n;
    let f = dyn[al] |x: Int| -> Int { *r = x; x };
    let v = f(1);
    destroy f;
    v
}

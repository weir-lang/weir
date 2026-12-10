// corpus.md §5.K.54 A-closure-capture-repointed-through ✅ R-Escape: a store into a boxed capture's contents re-points it before the closure runs; called by name, its body runs on the state there, where `(*b).r` points at `a`
// A-closure-repointed-field-store with the store made through the box: `(*b).r = &a` writes through `b`, a capture of `g` whose type carries a borrow. Its body runs at `out = g()` (decision 740), where `(*b).r` borrows `a`. Was rejected statically when the body was judged once at the literal. Value 1.
//~ OUTCOME value 1
struct S: forget { r: &Int }
fn main[al: Alloc]() -> Int {
    let a = 1;
    let b = new[al] S { r: &a };
    let out = &a;
    {
        let inner = 2;
        let g = || -> &Int { let z = inner; (*b).r };
        (*b).r = &a;
        out = g();
    };
    let v = *out;
    destroy b;
    v
}

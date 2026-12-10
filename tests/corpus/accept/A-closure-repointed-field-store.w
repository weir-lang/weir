// corpus.md §5.K.34 A-closure-repointed-field-store ✅ R-Escape: a store into a field of a borrowing capture re-points it before the closure runs; called by name, its body runs on the state there, where `s.r` points at `a`
// `s.r = &a` stores into `s`, a capture of `g` whose type carries a borrow. Its body runs at `out = g()` (decision 740), where `s.r` borrows `a`, which outlives `out`. Was rejected statically when the body was judged once at the literal, `s.r` pointing at any owned capture (W-ClosureBorrow clause 6). Value 1.
//~ OUTCOME value 1
struct S: forget copy { r: &Int }
fn main() -> Int {
    let a = 1;
    let s = S { r: &a };
    let out = &a;
    {
        let inner = 2;
        let g = || -> &Int { let z = inner; s.r };
        s.r = &a;
        out = g();
    };
    *out
}

// corpus.md §5.K.77 A-fact-closure-body-runs-here ✅ R-OverflowFact × W-ClosureBorrow: a closure called by name forgets what its body forgets where it runs, not every fact its write set reaches
// `f` writes `p.a` through its capture of `p`; its body runs at `f()` and forgets the fields read through a borrow that end in `a`, so `p.b < 10` survives the call and proves `add_proved(p.b, 1usize)` (decision 761; before it, `f`'s write set, `*p`, forgot `p.b` too). 3 + 1.
//~ OUTCOME value 4
struct S: forget { a: usize, b: usize }
fn g(p: &mut S) -> usize {
    let f = || -> Unit { p.a = 1usize; };
    if p.b < 10usize {
        f();
        add_proved(p.b, 1usize)
    } else {
        0usize
    }
}
fn main() -> usize {
    let s = S { a: 0usize, b: 3usize };
    g(&mut s)
}

// corpus.md §5.R.6 A-shape-closure-writes-payload ✅ A closure handed to a function, or called by name, writes through an `&mut` into an enum's payload, more than once: it changes no shape its capture stands on (R-ShapeStable clause 13), so the borrow and the closure are used again (decision 16351)

//~ OUTCOME value 28
enum Opt: forget { Gone, Here(Int) }
fn twice(f: fn() -> Unit) -> Unit { f(); f() }
fn main() -> Int {
    let o = Here(10);
    match &mut o {
        Here(k) => {
            twice(|| -> Unit { *k = *k +% 5 });
            twice(|| -> Unit { *k = *k +% 1 });
            let g = || -> Unit { *k = *k +% 1 };
            g();
            g();
            twice(g);
            twice(g);
            *k
        },
        Gone => 0,
    }
}

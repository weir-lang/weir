// corpus.md §5.R.6 R-shape-closure-writes-enclosing ❌ R-Escape, R-Loan: a closure handed to a function writes through an `&mut` into a payload, then replaces the enum through the borrow that payload came from: its capture's shape may be gone at its next run, and after the call (R-ShapeStable clause 13)

//~ ERROR R-Loan @11
//~ ERROR R-Escape @11
//~ ERROR R-Escape @12
enum Opt: forget { Gone, Here(Int) }
fn twice(f: fn() -> Unit) -> Unit { f(); f() }
fn clear(k: &mut Opt) -> Int {
    match &mut *k {
        Here(j) => {
            twice(|| -> Unit { *j = 1; *k = Gone });
            *j
        },
        Gone => 0,
    }
}
fn main() -> Int {
    let o = Here(10);
    clear(&mut o)
}

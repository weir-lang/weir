// corpus.md §5.R.6 R-shape-closure-writes-beside-capture ❌ R-Escape, R-Loan: a closure captures a payload borrow and the local `&mut` it was made from, and changes the shape through that one: the body's own check keeps the payload borrow, made beside its writer (decision 15300), so the closure may keep neither (R-ShapeStable clause 13)

//~ ERROR R-Loan @12
//~ ERROR R-Escape @12
//~ ERROR R-Escape @13
enum Opt: forget { Gone, Here(Int) }
fn run(f: fn() -> Unit) -> Unit { f() }
fn main() -> Int {
    let o = Here(1);
    let k = &mut o;
    match &mut *k {
        Here(j) => { run(|| -> Unit { *j = 2; *k = Gone });
            *j },
        Gone => 0,
    }
}

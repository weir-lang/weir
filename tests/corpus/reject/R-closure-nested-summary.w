// corpus.md §5.W.13 R-closure-nested-summary ❌ R-Escape: a closure calling a summarised closure carries its stores
// `twice` captures `keep`, whose summary is renamed into `twice`'s captures, so `twice(&y)` stores `y` into `best`.
//~ ERROR R-Escape @9
//~ UNCHECKED violation borrow-liveness
struct Best: forget { r: &Int }
fn main() -> Int {
    let x = 3;
    let best = Best { r: &x };
    let keep = |c: &Int| -> Unit { best.r = c; };
    let twice = |c: &Int| -> Unit { keep(c); keep(c) };
    { let y = 9; twice(&y); () };
    *best.r
}

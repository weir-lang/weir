// corpus.md §5.D.1 R-sig-origin-lie ❌ R-Escape
// `pick(a: &Int, b: &Int) -> &{a} Int { b }` declares that its result borrows only from `a`, but returns `b`; rejected by R-Escape so a caller dropping `b`'s referent cannot dangle (borrow-liveness monitor).
//~ ERROR R-Escape @5
//~ UNCHECKED violation borrow-liveness
fn pick(a: &Int, b: &Int) -> &{a} Int { b }
fn main() -> Int {
    let x = 1;
    let r = { let y = 2; pick(&x, &y) };
    *r
}

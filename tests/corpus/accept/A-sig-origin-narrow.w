// corpus.md §5.D.1 A-sig-origin-narrow ✅ R-Escape
// `first(a: &Int, b: &Int) -> &{a} Int { a }` declares that its result borrows only from `a`, so the caller's result may outlive `b`'s referent `y` (value 7).
//~ OUTCOME value 7
fn first(a: &Int, b: &Int) -> &{a} Int { a }
fn main() -> Int {
    let x = 7;
    let r = { let y = 2; first(&x, &y) };
    *r
}

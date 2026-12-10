// corpus.md §5.K.6 A-borrow-store-local ✅ R-Escape

// `s.r = &other` on a local struct is a store into local storage; `other` outlives `s`. A store into a local struct field replaces its borrow; `other` outlives `s`.
//~ OUTCOME value 2
struct S: forget { r: &Int }
fn main() -> Int {
    let outer = 0;
    let other = 2;
    let s = S { r: &outer };
    s.r = &other;
    *s.r
}

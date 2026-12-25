// corpus.md §5.K.207 R-escape-param-field-borrows-local ❌ R-Escape: a borrow of a local is assigned to a field of a parameter, which the body then forgets
// As R-escape-param-borrows-local through a field.
//~ ERROR R-Escape @6
//~ UNCHECKED outcome
struct S: forget { r: &Int }
fn g(a: S) -> Int { let x = 1; a.r = &x; let n = *a.r; forget a; n }
fn main() -> Int { let y = 3; g(S { r: &y }) }

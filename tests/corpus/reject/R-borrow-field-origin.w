// corpus.md §5.K.5 R-borrow-field-origin ❌ R-Escape

// A borrow read from a field keeps the origin it was stored with. A borrow read out of a struct field keeps the origin it was stored with.
//~ ERROR R-Escape @8
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
fn main() -> Int {
    let b = { let x = 1; let s = S { r: &x }; s.r };
    *b
}
//| let b = { let x = 1; let s = S { r: &x }; s.r }; *b

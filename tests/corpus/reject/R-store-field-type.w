// corpus.md §5.K.4 R-store-field-type ❌ W-Type

// A store into a field that is not home-relative is still type-checked.
//~ ERROR W-Type @6
struct S: forget { x: Int }
fn main() -> Unit { let s = S { x: 1 }; s.x = true; () }
//| let s = S { x: 1 }; s.x = true

// corpus.md §5.V R-prelude-option-redeclared ❌ W-Name
// The prelude's items are declared once: a user `Option` with `Some(Bool)` replaced the prelude's in the checker, while `checked_add` still made the prelude's `Some(i32)`, so `if b` branched on an `i32` (decision 245; ill-formed run).
//~ ERROR W-Name @5
//~ UNCHECKED ill-formed
enum Option<T: linear>: forget copy { Some(Bool), None }
fn main() -> Int {
    match checked_add(1i32, 2i32) { Some(b) => if b { 1 } else { 2 }, None => 0 }
}

// corpus.md §5.T R-enum-field-access ❌ W-Type
//~ ERROR W-Type @7
//~ UNCHECKED ill-formed
enum E: forget { A(Int), B }
fn main() -> Int {
    let e = A(1);
    e.x
}

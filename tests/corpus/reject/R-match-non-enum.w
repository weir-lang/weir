// corpus.md §5.T R-match-non-enum ❌ W-Type
//~ ERROR W-Type @6
//~ UNCHECKED ill-formed
enum E: forget { A, B }
fn main() -> Int {
    match 1 { A => 0, B => 1 }
}

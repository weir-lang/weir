// corpus.md §5.T R-match-non-exhaustive ❌ W-Match
//~ ERROR W-Match @6
enum E: forget { A(Int), B, C }
fn main() -> Int {
    let e = C;
    match e { A(x) => x, B => 0 }
}

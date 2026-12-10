// corpus.md §5.T R-match-duplicate-variant ❌ W-Match
//~ ERROR W-Match @6
enum E: forget { A(Int), B }
fn main() -> Int {
    let e = B;
    match e { A(x) => x, B => 0, B => 1 }
}

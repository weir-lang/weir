// corpus.md §5.T R-match-or-arm-duplicate ❌ W-Match: a variant named in an arm with several is matched once, so naming it again in another arm is refused

// W-Match counts each variant of every arm: `B` in `A(_) | B` and again alone.
//~ ERROR W-Match @8
enum E: forget { A(Int), B }
fn main() -> Int {
    let e = B;
    match e { A(_) | B => 0, B => 1 }
}

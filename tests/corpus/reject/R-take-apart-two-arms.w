// corpus.md §5.T R-take-apart-two-arms ❌ W-Match: a `match` taking a struct apart has exactly one arm with one pattern (W-Match clause 3)
// The second arm is refused where its pattern is.
//~ ERROR W-Match @8
//~ UNCHECKED ill-formed
struct Entry: forget { k: Int, v: Int }
fn main() -> Int {
    let e = Entry { k: 7, v: 1 };
    match e { Entry(k, _) => k, Entry(_, v) => v }
}

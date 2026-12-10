// corpus.md §5.T R-match-arm-consume-disagree ❌ R-Linear
//~ ERROR R-Linear @9
//~ UNCHECKED violation linear
struct Tok: linear { n: Int }
enum E: forget { A, B }
fn main() -> Int {
    let t = Tok { n: 1 };
    let e = B;
    match e { A => discard t, B => () };
    0
}

// corpus.md §5.T R-match-wildcard-linear-payload ❌ R-Linear
//~ ERROR R-Linear @8
//~ UNCHECKED violation linear
struct Tok: linear { n: Int }
enum E: linear { A(Tok), B }
fn main() -> Int {
    let e = A(Tok { n: 1 });
    match e { A(_) => 1, B => 0 }
}

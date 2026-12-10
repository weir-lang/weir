// corpus.md §5.T R-enum-linear-variant-dropped ❌ R-Linear
//~ ERROR R-Linear @7
//~ UNCHECKED violation linear
struct Tok: linear { n: Int }
enum E: linear { A(Tok), B(Int) }
fn main() -> Int {
    let e = A(Tok { n: 1 });
    0
}

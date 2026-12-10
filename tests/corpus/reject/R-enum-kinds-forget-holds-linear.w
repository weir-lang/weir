// corpus.md §5.T R-enum-kinds-forget-holds-linear ❌ R-Kinds
//~ ERROR R-Kinds @4
struct Tok: linear { n: Int }
enum E: forget { A(Tok), B }
fn main() -> Int {
    let e = A(Tok { n: 1 });
    forget e;
    0
}

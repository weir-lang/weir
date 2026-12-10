// corpus.md §5.T R-match-abort-in-arm-payload ❌ R-Edge
//~ ERROR R-Edge @8
//~ UNCHECKED violation linear
struct Tok: linear { n: Int }
enum E: linear { A(Tok), B }
fn main[t: Throw]() -> Int {
    let e = A(Tok { n: 1 });
    match e { A(tok) => { t.throw("err"); discard tok; 1 }, B => 0 }
}

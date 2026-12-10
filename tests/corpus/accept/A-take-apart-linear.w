// corpus.md §5.T A-take-apart-linear ✅ W-Match clause 3: taking apart a `linear` struct consumes it (R-Linear), leaving its fields to their binders: here two `Int`s, which owe nothing
// `t` is not used again and needs no `discard`. 3 + 4.
//~ OUTCOME value 7
struct Tok: linear { a: Int, b: Int }
fn main() -> Int {
    let t = Tok { a: 3, b: 4 };
    match t { Tok(a, b) => a +% b }
}
//| let Tok { a, b } = t;

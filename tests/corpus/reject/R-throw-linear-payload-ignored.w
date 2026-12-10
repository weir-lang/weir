// corpus.md §5.V R-throw-linear-payload-ignored ❌ R-Linear
// A `raise` clause of `Throw<Tok>` receives the linear payload `e: Tok` and must consume it before the clause scope ends (R-Linear; linear monitor).
//~ ERROR R-Linear @6
//~ UNCHECKED violation linear
struct Tok: linear { n: Int }
handler CatchTok for Throw<Tok> { raise throw(e: Tok) { 0 } }
fn main() -> Int {
    with t = CatchTok { t.throw(Tok { n: 1 }) }
}

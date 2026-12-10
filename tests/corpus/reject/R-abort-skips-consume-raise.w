// corpus.md §5.K.8 R-abort-skips-consume-raise ❌ R-Linear

// As R-abort-skips-consume-cancel, caught by a `raise` clause (linear monitor).
//~ ERROR R-Linear @10
//~ UNCHECKED violation linear
struct Tok: linear { n: Int }
handler Stop for Throw { raise throw(m: Str) { event("stop"); () } }
fn main() -> Int {
    let v = Tok { n: 1 };
    with c = Stop { if true { c.throw("x") } else { () }; discard v; };
    0
}

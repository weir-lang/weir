// corpus.md §5.S.2 R-escape-self-loan-destructure ❌ R-Escape: a value holding a loan of its own field destructured by value, its borrow field read after (decision 10790)
// `let p = s` moves `s`, and `b`, read out of `p`, carries what `p` reaches, `s` among it (R-Escape clause 1, R-Store clause 1), so `*b` uses the moved `s` (clause 9). Rust refuses the move (E0505). Unchecked, object-liveness reports the read.
//~ ERROR R-Escape @14
//~ ERROR R-Escape @15
//~ ERROR R-Escape @16
//~ UNCHECKED violation object-liveness
struct S: forget { a: Int, b: &Int }
fn main() -> Int {
    let x = 0;
    let s = S { a: 41, b: &x };
    s.b = &s.a;
    {
        let p = s;
        let a = p.a;
        let b = p.b;
        *b +% a
    }
}

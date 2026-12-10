// corpus.md §5.S.2 R-escape-self-loan-through-local ❌ R-Escape: the self-loan reaches `s.b` through a local (`let r = &s.a; s.b = r`), then `let t = s` moves `s` (decision 10790)
// What `s` holds after the store is `r`'s origins, among them the loan of `s.a`, so `s` depends on itself whatever carried the borrow there; `*t.b` uses `t`, which depends on the moved `s` (R-Escape clause 9). Rust refuses the move (E0505). Unchecked, object-liveness reports the read.
//~ ERROR R-Escape @12
//~ UNCHECKED violation object-liveness
struct S: forget { a: Int, b: &Int }
fn main() -> Int {
    let x = 0;
    let s = S { a: 41, b: &x };
    let r = &s.a;
    s.b = r;
    let t = s;
    *t.b
}

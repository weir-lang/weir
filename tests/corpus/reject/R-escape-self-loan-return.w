// corpus.md §5.S.2 R-escape-self-loan-return ❌ R-Escape: `make` stores `&s.a` into `s.b` and returns `s`, whose `b` then points into `make`'s ended frame (decision 10790)
// `s` holds a loan of its own storage, so it depends on itself (R-Store clause 1), and the value leaving `make` reaches `s`, which ends there (R-Escape clause 10). Rust refuses it (E0515). Unchecked, borrow-liveness reports `*s.b` in `main`.
//~ ERROR R-Escape @9
//~ UNCHECKED violation borrow-liveness
struct S: forget { a: Int, b: &Int }
fn make(x: &Int) -> S {
    let s = S { a: 41, b: x };
    s.b = &s.a;
    s
}
fn main() -> Int {
    let x = 0;
    let s = make(&x);
    *s.b
}

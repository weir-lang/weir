// corpus.md §5.S.2 A-escape-self-loan-read-in-place ✅ value 42: `s.b = &s.a` then `*s.b` read where `s` lives: a value depending on itself is used while it is owned (decision 10790)
// The store keeps `s` among what `s` holds, since the value lends `s`'s own storage (R-Store clause 1), and `s` is owned at the read (R-Escape clause 9). Rust accepts it.
//~ OUTCOME value 42
struct S: forget { a: Int, b: &Int }
fn main() -> Int {
    let x = 0;
    let s = S { a: 41, b: &x };
    s.b = &s.a;
    *s.b +% 1
}

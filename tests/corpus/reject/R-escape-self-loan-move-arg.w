// corpus.md §5.S.2 R-escape-self-loan-move-arg ❌ R-Escape: `s.b = &s.a` leaves `s` holding a loan of its own field, and passing `s` by value moves the storage that loan lends (decision 10790)
// The store into `s.b`, every part of `S` able to hold a borrow, replaces what `s` holds (R-Store clause 1), and the value holds a loan of `s.a`, so `s` keeps depending on itself: the argument then depends on `s`, moved by that use (R-Escape clause 9). Base dropped `s` from what it held whatever the value borrowed, so `take` read `*v.b` from the moved-out `s.a`. Rust refuses it (E0505). Unchecked, object-liveness reports the read.
//~ ERROR R-Escape @11
//~ UNCHECKED violation object-liveness
struct S: forget { a: Int, b: &Int }
fn take(v: S) -> Int { *v.b }
fn main() -> Int {
    let x = 0;
    let s = S { a: 41, b: &x };
    s.b = &s.a;
    take(s)
}

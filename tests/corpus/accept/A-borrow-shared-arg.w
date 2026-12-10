// corpus.md §5.K.6 A-borrow-shared-arg ✅ R-Escape

// Only arguments that reach storage through `&mut` absorb a call's origins: `peek(&s, &inner)` leaves `s` alone.
//~ OUTCOME value 4
struct S: forget { r: &Int }
fn peek(s: &S, x: &Int) -> Int { *s.r +% *x }
fn main() -> Int {
    let outer = 1;
    let s = S { r: &outer };
    let n = { let inner = 2; peek(&s, &inner) };
    *s.r +% n
}

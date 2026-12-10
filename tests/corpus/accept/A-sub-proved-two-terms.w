// corpus.md §5.K.33 A-sub-proved-two-terms ✅ R-OverflowFact: `sub_proved` of two different terms, or of a literal and a term, is bounded by its operands' offsets and type range
// (kills `src/check/facts.rs:1477:74: replace + with - in Checker<'p>::check_proved`, `src/check/facts.rs:1477:74: replace + with * in Checker<'p>::check_proved`, `src/check/facts.rs:1477:69: replace - with + in Checker<'p>::check_proved`, `src/check/facts.rs:1480:65: replace - with + in Checker<'p>::check_proved`, `src/check/facts.rs:1480:60: replace - with + in Checker<'p>::check_proved`, `src/check/facts.rs:1481:33: replace || with && in Checker<'p>::check_proved`, `src/check/facts.rs:1482:33: replace || with && in Checker<'p>::check_proved`, `src/check/facts.rs:1492:25: delete match arm (ProvedOp::Sub, ..) in Checker<'p>::check_proved`, `src/check/facts.rs:1494:74: replace - with + in Checker<'p>::check_proved`, `src/check/facts.rs:1494:74: replace - with / in Checker<'p>::check_proved`, `src/check/facts.rs:1495:75: replace - with + in Checker<'p>::check_proved`, `src/check/facts.rs:1495:75: replace - with / in Checker<'p>::check_proved`, `src/check/facts.rs:1496:30: delete ! in Checker<'p>::check_proved`) `f`'s `(x − 1) − (y + 1)` has exactly `x − y <= 129` for its top (`127 + 1 + 1`) and `g`'s `x − (y − 1)` exactly `y − x <= 128` for its bottom (`128 + 1`), each other side by `y <= x` or `x <= y`; `m`'s bottom holds only by `y − x <= 128` (not `y <= x`), `k`'s only by `y <= 0` with `x` itself as the lower `isize` bound, and `c`'s `5 − y` needs `-122 <= y <= 133` with `y` possibly positive. Value 8 − 9 − 10 − 15 = -26.
//~ OUTCOME value -26
fn f[p: Panic](x: i8, z: i8, y: i8) -> i8 requires x <= z + 65i8, z <= y + 64i8, y <= x {
    sub_proved(sub[p](x, 1i8), add[p](y, 1i8))
}
fn g[p: Panic](x: i8, z: i8, y: i8) -> i8 requires y <= z + 64i8, z <= x + 64i8, x <= y {
    sub_proved(x, sub[p](y, 1i8))
}
fn m(x: i8, y: i8) -> i8 requires 0i8 <= y, y <= x + 100i8 { sub_proved(x, y) }
fn k(x: isize, y: isize) -> isize requires y == 0isize { sub_proved(x, y) }
fn c(y: i8) -> i8 requires 0i8 <= y + 122i8 { sub_proved(5i8, y) }
fn main[p: Panic]() -> i8 {
    let a = f[p](10i8, 5i8, 0i8);
    let b = g[p](0i8, 5i8, 10i8);
    let d = m(50i8, 60i8);
    let e = k(7isize, 0isize);
    let h = c(20i8);
    a +% b +% d +% h
}

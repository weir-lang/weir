// corpus.md §5.W.1 A-fact-bounds-of-operations ✅ R-OverflowFact: a sum or difference is bounded by its operands' bounds at any depth, so two variables added, a third subtracted from a difference, a difference plus a literal bound to a local, and a remainder of a difference are each proved
// One procedure (clause 17, decision 4550): `a + b` under `a <= 100`, `b <= 100` is at most `200` (line 4); `(n - w) - k` is at least `n - 10 - k >= 0` (line 6); `x = (n - w) + 1` keeps `x <= n`, so `n - x` stays at least `0` (line 10); `x = rem[p](a - b, 10)` keeps `x >= 0`, its dividend's lower bound being `0` under `b <= a`, so `x - 120` stays at least `-128` (line 14). Values 200, 0, 4 and -113: 91.
//~ OUTCOME value 91
fn two(a: u8, b: u8) -> u8 requires a <= 100u8, b <= 100u8 { add_proved(a, b) }
fn three(n: u8, w: u8, k: u8) -> u8 requires w <= 10u8, k + 10u8 <= n {
    sub_proved(sub_proved(n, w), k)
}
fn bound(n: u8, w: u8) -> u8 requires w <= n, w > 0u8 {
    let x = add_proved(sub_proved(n, w), 1u8);
    sub_proved(n, x)
}
fn rem_of[p: Panic](a: i8, b: i8) -> i8 requires b <= a {
    let x = rem[p](sub[p](a, b), 10i8);
    sub_proved(x, 120i8)
}
fn main[p: Panic]() -> Int {
    wrap<u8, Int>(two(100u8, 100u8)) +% wrap<u8, Int>(three(50u8, 10u8, 40u8))
        +% wrap<u8, Int>(bound(200u8, 5u8)) +% wrap<i8, Int>(rem_of[p](100i8, 3i8))
}
//| fn two(a: u8, b: u8) -> u8 requires a <= 100u8, b <= 100u8 { a + b }
//| fn three(n: u8, w: u8, k: u8) -> u8 requires w <= 10u8, k + 10u8 <= n { n - w - k }
//| fn bound(n: u8, w: u8) -> u8 requires w <= n, w > 0u8 {
//|     let x = n - w + 1u8;
//|     n - x
//| }

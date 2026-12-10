// corpus.md §5.K.33 R-sub-proved-one-side ❌ R-OverflowFact: `sub_proved` needs both of the result's bounds, and with a term on the right `x <= 127` alone is no top
// (kills `src/check/facts.rs:1479:37: replace && with || in Checker<'p>::check_proved`, `src/check/facts.rs:1495:33: replace && with || in Checker<'p>::check_proved`) In `h`, `y <= x` bounds `x − y` below, but `x − y <= 127` needs `0 <= y` besides `x <= 127`; in `c`, `5 − y <= 127` needs `-122 <= y`, which nothing gives, though `y <= 133` always holds. Unchecked, `h(100, -100)` overflows.
//~ ERROR R-OverflowFact @6
//~ ERROR R-OverflowFact @7
//~ UNCHECKED violation fact
fn h(x: i8, y: i8) -> i8 requires y <= x { sub_proved(x, y) }
fn c(y: i8) -> i8 { sub_proved(5i8, y) }
fn main() -> i8 {
    let y = sub_proved(0i8, 100i8);
    h(100i8, y) +% c(0i8)
}

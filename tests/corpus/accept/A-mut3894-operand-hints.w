// corpus.md §5.K.195 A-mut3894-operand-hints ✅ W-Type, R-OverflowFact: with no expected type, the first operand's type is the one a later literal takes: `select_unpredictable(c, x, 2)` and `add_proved(x, 2)` with `x: u8` read `2` as `2u8` (decision 3894)
// Kills `check_select_unpredictable`'s hint guard `scalar(&a.ty)` and `check_proved`'s `int_range(&a.ty).is_some()` replaced with `false`, each of which left the literal an `Int` against a `u8` operand. `3 + (5 + 2)` = 10, natively too.
//~ OUTCOME value 10
//~ EVERY value 10
fn proved(x: u8) -> Int {
    if x <= 10u8 {
        let r = add_proved(x, 2);
        from<u8, Int>(r)
    } else {
        0
    }
}

fn main() -> Int {
    let x = 3u8;
    let s = select_unpredictable(true, x, 2);
    from<u8, Int>(s) +% proved(5u8)
}

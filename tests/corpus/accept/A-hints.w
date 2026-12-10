// corpus.md §5.W.24 A-hints ✅ W-Type: `spin_loop()` is a `Unit` that changes nothing; `select_unpredictable(c, a, b)` evaluates both operands and gives `a` when `c` holds, at `Int`, a fixed-width integer, a float and `Bool` (decision 3884)
// The coin picks `3u8` or `9u8`; the other selections are fixed: `7 + 2 + 1 + {3, 9}`, so 13 or 19, natively too (one `select` with `!unpredictable`).
//~ OUTCOMES value 13 | value 19
fn main() -> Int {
    spin_loop();
    let a = select_unpredictable(true, 7, 8);
    let b = select_unpredictable(false, 1.5, 2.0);
    let c = select_unpredictable(a > 5, true, false);
    let d = select_unpredictable(coin(), 3u8, 9u8);
    a +% sat<f64, Int>(b) +% (if c { 1 } else { 0 }) +% from<u8, Int>(d)
}

// corpus.md §5.W.1 A-rem-fact-signed-sign ✅ R-OverflowFact: a signed remainder is below its positive divisor, and not negative when the dividend is not (decision 2061)
// With `0 < n` and `0 <= x`, `r = rem_proved(x, n)` gives `r < n` and `0 <= r`, so `(n - 1) - r` lies in `0..n`, within `i32`. The trapping `rem[p]` returns only with the same value, so `s` gets the same facts. 17 % 5 = 2, 4 - 2 = 2: value 2.
//~ OUTCOME value 2
fn f[p: Panic](x: i32, n: i32) -> i32 {
    if 0i32 < n {
        if 0i32 <= x {
            let r = rem_proved(x, n);
            let t = sub_proved(sub_proved(n, 1i32), r);
            let s = rem[p](x, n);
            sub_proved(sub_proved(n, 1i32), s)
        } else { 0i32 }
    } else { 0i32 }
}
fn main[p: Panic]() -> i32 { f[p](17i32, 5i32) }

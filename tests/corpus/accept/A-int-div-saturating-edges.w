// corpus.md §5.K.33 A-int-div-saturating-edges ✅ `checked_div`/`checked_rem` overflow only at `MIN / -1`, and `saturating_sub`/`saturating_mul` compute the difference and product
// (kills `src/interp/arith.rs:78:49: replace && with || in checked_eval`, `src/interp/arith.rs:78:33: replace == with != in checked_eval`, `src/interp/arith.rs:78:54: replace == with != in checked_eval`, `src/interp/arith.rs:78:57: delete - in checked_eval`, `src/interp/builtin.rs:315:68: replace - with + in M<'a, 'p, 't>::builtin_done`, `src/interp/builtin.rs:315:68: replace - with / in M<'a, 'p, 't>::builtin_done`, `src/interp/builtin.rs:316:68: replace * with + in M<'a, 'p, 't>::builtin_done`) `-7 / -1`, `MIN / 2` and `MIN % 1` are all `Some` (a mutant's `None` panics on `unwrap`), and `saturating_sub(5, 3) + saturating_mul(3, 5)` is 17. Value 7 - 64 + 0 + 17 = -40.
//~ OUTCOME value -40
fn main[pn: Panic]() -> i8 {
    let min_i8 = sat<i16, i8>(0i16 -% 128i16);
    let a = unwrap<i8>[pn](checked_div(0i8 -% 7i8, 0i8 -% 1i8));
    let b = unwrap<i8>[pn](checked_div(min_i8, 2i8));
    let c = unwrap<i8>[pn](checked_rem(min_i8, 1i8));
    let s = sat<u8, i8>(saturating_sub(5u8, 3u8) +% saturating_mul(3u8, 5u8));
    a +% b +% c +% s
}

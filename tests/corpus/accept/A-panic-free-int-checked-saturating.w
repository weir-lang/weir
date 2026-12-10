// corpus.md §5.W A-panic-free-int-checked-saturating ✅ R-PanicSite
// The `checked_*` and `saturating_*` built-ins take `Int` as they take a fixed-width type (clause 4, decision 4305): `Int`'s bounds are `i64`'s, `checked_*` is `None` exactly where the trapping form would trap (overflow, a zero divisor, `MIN / -1`), and `saturating_*` clamps there; none performs anything, so `main` has an empty row.
//~ OUTCOME value 1111111111
fn digit(o: Option<Int>, want: Int) -> Int {
    match o {
        Some(v) => if v == want { 1 } else { 0 },
        None => 0,
    }
}
fn none(o: Option<Int>) -> Int {
    match o {
        Some(v) => 0,
        None => 1,
    }
}
fn main() -> Int {
    let max = 9223372036854775807;
    let min = 0 -% max -% 1;
    let a = none(checked_mul(3037000500, 3037000500));
    let b = digit(checked_mul(3037000499, 3037000499), 9223372030926249001);
    let c = none(checked_add(max, 1)) *% 10 +% none(checked_sub(min, 1));
    let d = none(checked_div(min, 0 -% 1)) *% 10 +% none(checked_rem(7, 0));
    let e = digit(checked_div(min, 2), 0 -% 4611686018427387904);
    let f = if saturating_add(max, 1) == max { 1 } else { 0 };
    let g = if saturating_sub(min, 5) == min { 1 } else { 0 };
    let h = if saturating_mul(min, 2) == min { 1 } else { 0 };
    let i = if saturating_mul(min, 0 -% 1) == max { 1 } else { 0 };
    let j = if saturating_sub(10, 3) == 7 { 1 } else { 0 };
    a *% 1000000000 +% b *% 100000000 +% c *% 1000000 +% d *% 10000 +% e *% 1000 +% f *% 100 +% g *% 10 +% (h *% i *% j)
}

// corpus.md §5.W.16 A-const-fixed-width ✅ W-Const, R-IntLit: fixed-width `const`s keep their width at each use

// `A` is the `i8` -5 and `B` the `i64` -9000000000; `W`'s unsuffixed literals are `u8` (R-IntLit), so its initialiser wraps to 4, not 260. Each use is a value of the declared width: `A -% 125i8` wraps to 126, and `H +% H` wraps to 144 at `u8`. Value 144.
//~ OUTCOME value 144
const A: i8 = 0i8 -% 5i8;
const B: i64 = 0i64 -% 9000000000i64;
const W: u8 = 250 +% 10;
const H: u8 = 200u8;
fn main() -> u8 {
    let a = wrap<i8, u8>(A -% 125i8);
    let b = if B < 0i64 -% 8999999999i64 { 1u8 } else { 0u8 };
    if W == 4u8 { if a +% b == 127u8 { H +% H } else { 1u8 } } else { 2u8 }
}

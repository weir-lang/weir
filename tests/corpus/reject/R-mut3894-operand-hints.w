// corpus.md §5.K.195 R-mut3894-operand-hints ❌ W-Type, R-IntLit, W-Name: a built-in's first operand that is not of the type the built-in takes hands the later operands the expected type, not its own, and the condition of `select_unpredictable` is checked against `Bool` whatever the expected type: `300` against `u8` is out of range wherever the context expects `u8`; an operand already in error adds no float-type error (decision 3894)
// Kills `check_fixed_pair`'s hint guard `arith(&a.ty)` replaced with `true` (line 14 loses R-IntLit), `check_select_unpredictable`'s `(0, _)` arm deleted (line 16 gains R-IntLit) and guard `scalar(&a.ty)` replaced with `true` (line 18 loses R-IntLit), `check_proved`'s guard `int_range(&a.ty).is_some()` replaced with `true` (line 20 loses R-IntLit), and `check_float_op`'s guard `!matches!(x.ty, Ty::Error)` replaced with `true` (line 21 gains W-Type). Static only: none of these runs.
//~ ERROR W-Type @13
//~ ERROR R-IntLit @14
//~ ERROR W-Type @16
//~ ERROR W-Type @17
//~ ERROR R-IntLit @18
//~ ERROR W-Type @19
//~ ERROR R-IntLit @20
//~ ERROR W-Name @22
fn main() -> Int {
    let n = 1;
    let a: u8 = rotate_left(n,
        300);
    let b: u8 = select_unpredictable(
        300, 1u8, 2u8);
    let c: u8 = select_unpredictable(true, "s",
        300);
    let d: u8 = add_proved(1.5,
        300);
    let e = fsqrt({
        nope
    });
    0
}

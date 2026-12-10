// corpus.md §5.K.33 R-mutex-literal-width ❌ W-Type: `bit_and` of a `Mutex<u8>`'s contents and a `u16`; unchecked, `mutex<u8>` gives its `Int` operand the `u8` type, so the operands are ill-formed
// (kills `src/interp/builtin.rs:217:21: delete match arm Some(Ty::Fixed(it)) in M<'a, 'p, 't>::builtin_done`) Without the checker the literal `3` is an `Int`; `mutex<u8>` coerces it to `u8`, which `bit_and` cannot pair with `1u16`. Without the coercion the `Int` takes the `u16` type and the run ends in an outcome.
//~ ERROR W-Type @8
//~ UNCHECKED ill-formed
fn main[l: Lock]() -> u8 {
    let m = mutex<u8>(3);
    let v = l.with_lock(&m, |g: &mut u8| -> u8 { *g });
    bit_and(v, 1u16)
}

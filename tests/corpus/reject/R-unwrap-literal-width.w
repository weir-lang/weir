// corpus.md §5.K.33 R-unwrap-literal-width ❌ W-Type: `bit_and` of `unwrap<u8>`'s result and a `u16`; unchecked, `unwrap<u8>` gives its `Int` payload the `u8` type, so the operands are ill-formed
// (kills `src/interp/builtin.rs:439:17: delete match arm Ty::Fixed(it) in M<'a, 'p, 't>::panic_unwrap_op`) Without the checker the literal `3` is an `Int`; `unwrap<u8>` coerces it to `u8`, which `bit_and` cannot pair with `1u16`. Without the coercion the `Int` takes the `u16` type and the run ends in an outcome.
//~ ERROR W-Type @5
//~ UNCHECKED ill-formed
fn main[p: Panic]() -> u8 { bit_and(unwrap<u8>[p](Some<u8>(3)), 1u16) }

// corpus.md §5.K.33 R-mutex-type-arity ❌ W-TypeArity: `mutex<u8, u8>` gives two type arguments to a built-in that takes at most one; unchecked, ill-formed
// (kills `src/interp/builtin.rs:34:37: replace match guard targs.len() > 1 with false in M<'a, 'p, 't>::builtin`) The interpreter refuses the extra type argument as the checker does; the mutant reads the first and returns 1.
//~ ERROR W-TypeArity @5
//~ UNCHECKED ill-formed
fn main() -> u8 { let m = mutex<u8, u8>(3); 1u8 }

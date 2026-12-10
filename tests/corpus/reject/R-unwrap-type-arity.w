// corpus.md §5.K.33 R-unwrap-type-arity ❌ W-TypeArity: `unwrap<u8, u8>` gives two type arguments to a built-in that takes exactly one; unchecked, ill-formed
// (kills `src/interp/builtin.rs:40:36: replace match guard targs.len() != k with false in M<'a, 'p, 't>::builtin`) The interpreter refuses the wrong count as the checker does; the mutant reads the first and returns 3.
//~ ERROR W-TypeArity @5
//~ UNCHECKED ill-formed
fn main[p: Panic]() -> u8 { unwrap<u8, u8>[p](Some<u8>(3u8)) }

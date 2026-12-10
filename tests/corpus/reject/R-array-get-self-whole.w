// corpus.md §5.W.25 R-array-get-self-whole ❌ W-Type: an array built-in's operand `&self` in a clause is `self` used whole, reported though the array type cannot be read (hole 4567, found by `just deep`'s fixed mutant set)
// `array_arg` read `&self`'s type as `Ty::Error` and returned before checking the operand, so nothing was reported and the interpreter ran an ill-formed program.
//~ ERROR W-Type @6
//~ UNCHECKED ill-formed
effect Get { tail op get() -> Int; }
handler H(n: Int) for Get { tail get() { let s = array_get(&self, 0usize); 1 } }
fn main() -> Int { with h = H(3) { h.get() } }

// corpus.md §5.W.3 A-ensures-arg-offset-ghost ✅ R-EnsureFact: `at(add_proved(pick(9), 1))` judges `at`'s `i <= 4` where the arguments begin, on `i` the ghost of `pick`'s result plus 1, so the bound `pick`'s `ensures` gave that ghost against the constant `3` must hold there too (decision 9993)
// R-EnsureFact clause 4: a bound against a constant is a bound against `0`, which `Facts::meet_ghosts` adds to the terms it reads (the mutant `delete !` at its `contains` dropped it, decision 9998). Value 4.
//~ OUTCOME value 4
fn pick(n: usize) -> usize ensures result <= 3 { if n <= 3usize { n } else { 3usize } }
fn at(i: usize) -> usize requires i <= 4 { i }
fn main() -> usize { at(add_proved(pick(9usize), 1usize)) }

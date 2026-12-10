// corpus.md §5.R.8 R-choice-operand ❌ W-Type, W-Arity: `choice` takes one `Int`, the number of answers; a `Bool` count and a call with two counts are rejected
// Decision 4000. Static only: the interpreter reads the count as an `Int` (`ill-formed` otherwise).
//~ ERROR W-Type @6
//~ ERROR W-Arity @7
fn main() -> Int {
    let a = choice(true);
    let b = choice(2, 3);
    a +% b
}

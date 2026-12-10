// corpus.md §5.K.33 R-fact-builtin-arity ❌ W-Arity: a one-argument `add` is W-Arity, and the `let` binding it takes no fact from it
// (kills `src/check/facts.rs:803:52: replace match guard args.len() == 2 with true in Checker<'p>::affine_of`) `let x = add(1)` still reads its initialiser as a fact-fragment value; only a two-argument call is `a + b`, so the second operand is never looked for.
//~ ERROR W-Arity @6
//~ UNCHECKED ill-formed
fn main() -> Int {
    let x = add(1);
    x
}

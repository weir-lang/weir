// corpus.md §5.W.1 R-fact-if-picked-arm-writes ❌ R-EntryFact: `let rl = if x < 8 { { x = 100; x } } else { 0 }` picks its value after the `then` arm wrote `x`, so `x < 8` no longer holds where the binding reads it, and the binding learns nothing of the arms (R-OverflowFact clause 19): `array_get(&a8, rl)` into 8 elements is refused; run unchecked it indexes 100 and fires the `fact` monitor (decision 11976)
//~ ERROR R-EntryFact @8
//~ UNCHECKED violation fact
fn main() -> usize {
    let a8 = array_repeat(3usize, 8usize);
    let x = 7usize;
    let rl = if x < 8usize { { x = 100usize; x } } else { 0usize };
    array_get(&a8, rl)
}

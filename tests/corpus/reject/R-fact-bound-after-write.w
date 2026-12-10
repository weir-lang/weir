// corpus.md §5.W.1 R-fact-bound-after-write ❌ R-OverflowFact, R-EntryFact: in `x + ({ x = 0; 9 } % 5)` the second operand writes `x` after the first read it, so `x`'s facts where the sum is bounded are not the first operand's, and the sum is bounded only by `x`'s type
// Hole, found by review (decision 9593): `value_bounds` read every operand's bounds on the facts after the last operand ran, so a later operand that assigned a term an earlier one named gave the sum `s <= x + 4` with the new `x`, 0, and `t[s]` was accepted. An operand's bounds now count only when evaluating the operands after it writes nothing. Unchecked, `s` is 11 and the read fires `fact`.
//~ ERROR R-OverflowFact @8
//~ ERROR R-EntryFact @13
//~ UNCHECKED violation fact
fn main() -> usize {
    let x: usize = 7usize;
    let s = add_proved(x, rem_proved({
        x = 0usize;
        9usize
    }, 5usize));
    let t = array_repeat(1usize, 8usize);
    array_get(&t, s)
}

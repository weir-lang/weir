// corpus.md §5.K.196 R-mut-gate-fact-reassign-self-bound ❌ R-OverflowFact: `z = add[p](z, y)` under `1 <= y` bounds the new `z` by `y`'s side only: its bound `z + 1` against the old `z` names the value the assignment replaced, so it is dropped, and `z + 1` is unproved (clause 17, decision 4431)
// (kills `src/check/facts.rs:1583:48: replace match guard v.term == Some(Term::Local(id)) with false in Checker<'p>::bind_result_bounds`, as of b3dd1345, under which the new `z` was assumed at least `z + 1`, the facts became contradictory and `add_proved` was accepted) `g(126, 1)` makes `z` 127.
//~ ERROR R-OverflowFact @8
//~ UNCHECKED violation fact
fn g[p: Panic](x: i8, y: i8) -> i8 requires 1i8 <= y {
    let z = x;
    z = add[p](z, y);
    add_proved(z, 1i8)
}
fn main[p: Panic]() -> Int { wrap<i8, Int>(g[p](126i8, 1i8)) }

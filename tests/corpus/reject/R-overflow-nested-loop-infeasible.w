// corpus.md §5.W.1 R-overflow-nested-loop-infeasible ❌ R-OverflowFact: a loop on an unreachable path reaches its fixpoint
// Found by mutation (the checker hung): the inner loop runs on a path the facts make contradictory; contradictory facts are one value, so its iterations compare equal.
//~ ERROR R-OverflowFact @7
fn f() -> u32 {
    let i = 10u32;
    loop {
        i = add_proved(i, 1u32);
        if i == 10u32 { loop { i = add_proved(i, 1u32); () }; break } else { () }
    };
    i
}
fn main() -> u32 { f() }

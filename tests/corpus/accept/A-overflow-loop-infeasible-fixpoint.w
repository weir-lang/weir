// corpus.md §5.W.1 A-overflow-loop-infeasible-fixpoint ✅ R-OverflowFact: nested loops reached only under contradictory facts end their fixpoint, and stay unreachable
// The inner loops run under `i == 10` right after `i = 11`: their heads are contradictory, and two contradictory fact sets listing different bounds compared unequal, so the fixpoint never ended (mutation fuzzer, decision 428). Until decision 3869 the innermost `break` carried no fact, so the middle loop's back edge knew nothing and made its head feasible, and the innermost `add_proved` was R-OverflowFact; the `break` now carries its contradictory facts, the region stays unreachable and nothing in it is reported. The outer loop leaves after one pass: value 11.
//~ OUTCOME value 11
fn f() -> u32 {
    let i = 10u32;
    loop {
        i = 10u32;
        i = add_proved(i, 1u32);
        if i == 10u32 {
            loop {
                loop {
                    i = add_proved(i, 1u32);
                    if i == 10u32 { break } else { () }
                };
                ()
            };
            break
        } else { break }
    };
    i
}

fn main() -> u32 { f() }

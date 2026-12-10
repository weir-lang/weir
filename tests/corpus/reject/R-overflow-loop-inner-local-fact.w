// corpus.md §5.W.1 R-overflow-loop-inner-local-fact ❌ R-OverflowFact, W-Type: a loop head keeps no fact about a local its body declares
// A contradictory head took the back edge's facts whole, naming `mzm2`, declared in the body and rolled back with each pass, so the next pass read a dangling local (checker panic; mutation fuzzer, decision 428). The head now names only locals declared before the loop. Since decision 3869 the inner `break`'s contradictory facts keep the inner loops unreachable, so the innermost `add_proved` is no longer reported.
//~ ERROR R-OverflowFact @8
//~ ERROR W-Type @12
fn f() -> u32 {
    let i = 10u32;
    loop {
        i = add_proved(i, 1u32);
        if i == 10u32 {
            loop {
                loop {
                    if i { break } else {
                        i = add_proved(i, 1u32);
                        ()
                    }
                };
                let mzm2 = i;
                ()
            };
            break
        } else { () }
    };
    i
}

fn main() -> u32 { f() }

// corpus.md §5.W.1 R-fact-break-is-its-own ❌ R-OverflowFact: the facts a `break` carries are the ones at the `break`: `x = 0usize` there kills the outer `1 <= x`, so `sub_proved(x, 1usize)` after the loop is not proved (decision 3869)
//~ ERROR R-OverflowFact @9
//~ UNCHECKED violation fact
fn f(n: usize) -> usize {
    let x = n;
    if 1usize <= x {
        loop { x = 0usize; break };
        let y = 2usize;
        sub_proved(x, 1usize) +% y
    } else { 0usize }
}
fn main() -> Int { sat<usize, Int>(f(5usize)) }

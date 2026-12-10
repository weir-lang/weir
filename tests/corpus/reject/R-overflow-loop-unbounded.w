// corpus.md §5.W.1 R-overflow-loop-unbounded ❌ R-OverflowFact
// The back edge keeps no bound on `i`, so `add_proved(i, 1u32)` is rejected; the run ends at 10 before any overflow, so no `UNCHECKED` line.
//~ ERROR R-OverflowFact @7
fn f() -> u32 {
    let i = 0u32;
    loop {
        i = add_proved(i, 1u32);
        if i == 10u32 { break } else { () }
    };
    i
}
fn main() -> u32 {
    f()
}

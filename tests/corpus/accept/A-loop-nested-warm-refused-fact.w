// corpus.md §5.K.40 A-loop-nested-warm-refused-fact ✅ R-EntryFact: an inner loop entered with a fact its previous run's entry lacked iterates from its entry state, not from that run's fixpoint
// In the outer loop's first pass `x ≠ 0` and the sixteen `if`s give `x ≠ 0..16`, of which the fact fragment keeps the sixteen nearest 0 (`NE_CAP`), dropping `x ≠ 16`; `x = read(x)` drops `x ≠ 0` at the back edge, so in the second pass the inner loop is entered with `x ≠ 1..16`. That entry is not at or above the first run's (`HeadState::below`), so the inner loop does not start from the first run's fixpoint, which lacks `x ≠ 16`, and `g(x)`'s `requires` holds (decision 564). Value 20. (kills `src/check/flow.rs:333:9: replace HeadState::below -> bool with true`, `src/check/flow.rs:335:13`, `336:13`, `337:13` and `338:13: replace && with || in HeadState::below`, `src/check/expr.rs:1362:20: replace match guard run.locals == *locals && run.entry.below(entry) with true in Checker<'p>::check_loop`, `src/check/expr.rs:1362:42: replace && with || in Checker<'p>::check_loop`: R-EntryFact at `g(x)`)
//~ OUTCOME value 20
fn g(v: u32) -> u32 requires v != 16u32 { v }
fn read(n: u32) -> u32 { n }
fn main() -> u32 {
    let x = read(20u32);
    if x == 0u32 { return 0u32 } else { () };
    let i = 0u32;
    loop {
        if x == 1u32 { return 0u32 } else { () };
        if x == 2u32 { return 0u32 } else { () };
        if x == 3u32 { return 0u32 } else { () };
        if x == 4u32 { return 0u32 } else { () };
        if x == 5u32 { return 0u32 } else { () };
        if x == 6u32 { return 0u32 } else { () };
        if x == 7u32 { return 0u32 } else { () };
        if x == 8u32 { return 0u32 } else { () };
        if x == 9u32 { return 0u32 } else { () };
        if x == 10u32 { return 0u32 } else { () };
        if x == 11u32 { return 0u32 } else { () };
        if x == 12u32 { return 0u32 } else { () };
        if x == 13u32 { return 0u32 } else { () };
        if x == 14u32 { return 0u32 } else { () };
        if x == 15u32 { return 0u32 } else { () };
        if x == 16u32 { return 0u32 } else { () };
        let j = 0u32;
        loop {
            let y = g(x);
            if j < 2u32 { j = add_proved(j, 1u32) } else { break }
        };
        x = read(x);
        if i < 2u32 { i = add_proved(i, 1u32) } else { break }
    };
    x
}

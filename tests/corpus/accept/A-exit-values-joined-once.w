// corpus.md §5.U A-exit-values-joined-once ✅ W-Exit: a `return` value recorded before an `if` is joined once, not once per branch
// Forty `if`s each return on one branch, inside a loop and then after it. Both branches of each `if` carry the `return` values recorded before it, and the join holds each once (decision 581): the list used to double at every `if`, so the check never ended. `x` is 50, so no `return` runs; the result is 50.
//~ OUTCOME value 50
fn read(n: u32) -> u32 { n }
fn main() -> u32 {
    let x = read(50u32);
    let i = 0u32;
    loop {
        if x == 1u32 { return 1u32 } else { () };
        if x == 2u32 { return 2u32 } else { () };
        if x == 3u32 { return 3u32 } else { () };
        if x == 4u32 { return 4u32 } else { () };
        if x == 5u32 { return 5u32 } else { () };
        if x == 6u32 { return 6u32 } else { () };
        if x == 7u32 { return 7u32 } else { () };
        if x == 8u32 { return 8u32 } else { () };
        if x == 9u32 { return 9u32 } else { () };
        if x == 10u32 { return 10u32 } else { () };
        if x == 11u32 { return 11u32 } else { () };
        if x == 12u32 { return 12u32 } else { () };
        if x == 13u32 { return 13u32 } else { () };
        if x == 14u32 { return 14u32 } else { () };
        if x == 15u32 { return 15u32 } else { () };
        if x == 16u32 { return 16u32 } else { () };
        if x == 17u32 { return 17u32 } else { () };
        if x == 18u32 { return 18u32 } else { () };
        if x == 19u32 { return 19u32 } else { () };
        if x == 20u32 { return 20u32 } else { () };
        if x == 21u32 { return 21u32 } else { () };
        if x == 22u32 { return 22u32 } else { () };
        if x == 23u32 { return 23u32 } else { () };
        if x == 24u32 { return 24u32 } else { () };
        if x == 25u32 { return 25u32 } else { () };
        if x == 26u32 { return 26u32 } else { () };
        if x == 27u32 { return 27u32 } else { () };
        if x == 28u32 { return 28u32 } else { () };
        if x == 29u32 { return 29u32 } else { () };
        if x == 30u32 { return 30u32 } else { () };
        if x == 31u32 { return 31u32 } else { () };
        if x == 32u32 { return 32u32 } else { () };
        if x == 33u32 { return 33u32 } else { () };
        if x == 34u32 { return 34u32 } else { () };
        if x == 35u32 { return 35u32 } else { () };
        if x == 36u32 { return 36u32 } else { () };
        if x == 37u32 { return 37u32 } else { () };
        if x == 38u32 { return 38u32 } else { () };
        if x == 39u32 { return 39u32 } else { () };
        if x == 40u32 { return 40u32 } else { () };
        x = read(x);
        if i < 2u32 { i = add_proved(i, 1u32) } else { break }
    };
    if x == 1u32 { return 1u32 } else { () };
    if x == 2u32 { return 2u32 } else { () };
    if x == 3u32 { return 3u32 } else { () };
    if x == 4u32 { return 4u32 } else { () };
    if x == 5u32 { return 5u32 } else { () };
    if x == 6u32 { return 6u32 } else { () };
    if x == 7u32 { return 7u32 } else { () };
    if x == 8u32 { return 8u32 } else { () };
    if x == 9u32 { return 9u32 } else { () };
    if x == 10u32 { return 10u32 } else { () };
    if x == 11u32 { return 11u32 } else { () };
    if x == 12u32 { return 12u32 } else { () };
    if x == 13u32 { return 13u32 } else { () };
    if x == 14u32 { return 14u32 } else { () };
    if x == 15u32 { return 15u32 } else { () };
    if x == 16u32 { return 16u32 } else { () };
    if x == 17u32 { return 17u32 } else { () };
    if x == 18u32 { return 18u32 } else { () };
    if x == 19u32 { return 19u32 } else { () };
    if x == 20u32 { return 20u32 } else { () };
    if x == 21u32 { return 21u32 } else { () };
    if x == 22u32 { return 22u32 } else { () };
    if x == 23u32 { return 23u32 } else { () };
    if x == 24u32 { return 24u32 } else { () };
    if x == 25u32 { return 25u32 } else { () };
    if x == 26u32 { return 26u32 } else { () };
    if x == 27u32 { return 27u32 } else { () };
    if x == 28u32 { return 28u32 } else { () };
    if x == 29u32 { return 29u32 } else { () };
    if x == 30u32 { return 30u32 } else { () };
    if x == 31u32 { return 31u32 } else { () };
    if x == 32u32 { return 32u32 } else { () };
    if x == 33u32 { return 33u32 } else { () };
    if x == 34u32 { return 34u32 } else { () };
    if x == 35u32 { return 35u32 } else { () };
    if x == 36u32 { return 36u32 } else { () };
    if x == 37u32 { return 37u32 } else { () };
    if x == 38u32 { return 38u32 } else { () };
    if x == 39u32 { return 39u32 } else { () };
    if x == 40u32 { return 40u32 } else { () };
    x
}

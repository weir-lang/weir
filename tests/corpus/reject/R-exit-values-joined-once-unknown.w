// corpus.md §5.U R-exit-values-joined-once-unknown ❌ W-Name: the mutant of A-loop-nested-warm-refused-fact whose check never ended
// Found by mutation (decision 581): `g` is not declared. Sixteen `if`s that return sit in each of two loops in sequence; the `return` values the first loop recorded doubled at each `if` of the second loop, in each of its passes. The call of `g` is W-Name.
//~ ERROR W-Name @48
//~ UNCHECKED ill-formed
fn read(n: u32) -> u32 { n }
fn main() -> u32 {
    let x = read(20u32);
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
        x = read(x);
        if i < 2u32 { i = add_proved(i, 1u32) } else { break }
    };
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

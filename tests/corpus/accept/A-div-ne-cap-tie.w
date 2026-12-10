// corpus.md §5.K.41 A-div-ne-cap-tie ✅ R-OverflowFact: of 17 disequalities whose farthest from 0 are -8 and 8, a term drops 8, so `x != -8` stays
// The last `else` of a chain testing `x + 8` against 0 … 16 holds `x != -8` … `x != 8`, one past the 16 a term keeps; the farthest from 0 are -8 and 8, and of two as far the positive one goes (core.md R-OverflowFact clause 5), so `x != -8` stays and `div_proved(100, add_proved(x, 8))` needs no `Panic`. f(25) = 100 / 33 = 3. (kills `src/check/facts.rs:300:20: replace > with == in cap_ne` and `… replace > with >= …`: the term would keep 15 and lose `x != -8`; and `src/check/facts.rs:301:33: replace > with == in cap_ne` and `… replace > with >= …`: the tie would drop -8)
//~ OUTCOME value 3
fn f(x: Int) -> Int requires -100 <= x, x <= 100 {
    if add_proved(x, 8) == 0 { 0 }
    else if add_proved(x, 8) == 1 { 1 }
    else if add_proved(x, 8) == 2 { 2 }
    else if add_proved(x, 8) == 3 { 3 }
    else if add_proved(x, 8) == 4 { 4 }
    else if add_proved(x, 8) == 5 { 5 }
    else if add_proved(x, 8) == 6 { 6 }
    else if add_proved(x, 8) == 7 { 7 }
    else if add_proved(x, 8) == 8 { 8 }
    else if add_proved(x, 8) == 9 { 9 }
    else if add_proved(x, 8) == 10 { 10 }
    else if add_proved(x, 8) == 11 { 11 }
    else if add_proved(x, 8) == 12 { 12 }
    else if add_proved(x, 8) == 13 { 13 }
    else if add_proved(x, 8) == 14 { 14 }
    else if add_proved(x, 8) == 15 { 15 }
    else if add_proved(x, 8) == 16 { 16 }
    else { div_proved(100, add_proved(x, 8)) }
}
fn main() -> Int { f(25) }

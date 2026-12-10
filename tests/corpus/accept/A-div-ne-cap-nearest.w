// corpus.md §5.W.1 A-div-ne-cap-nearest ✅ R-OverflowFact: a term keeps the 16 disequalities nearest 0, so `x != 0` outlives a long `else if` chain
// The last `else` of a chain testing `x` against 0 … 20 holds 21 disequalities; past 16 the fact fragment drops the one farthest from 0 (core.md R-OverflowFact clause 5), so `x != 0` stays and `div_proved(100, x)` needs no `Panic`. f(25) = 4.
//~ OUTCOME value 4
fn f(x: Int) -> Int {
    if x == 0 { 0 }
    else if x == 1 { 1 }
    else if x == 2 { 2 }
    else if x == 3 { 3 }
    else if x == 4 { 4 }
    else if x == 5 { 5 }
    else if x == 6 { 6 }
    else if x == 7 { 7 }
    else if x == 8 { 8 }
    else if x == 9 { 9 }
    else if x == 10 { 10 }
    else if x == 11 { 11 }
    else if x == 12 { 12 }
    else if x == 13 { 13 }
    else if x == 14 { 14 }
    else if x == 15 { 15 }
    else if x == 16 { 16 }
    else if x == 17 { 17 }
    else if x == 18 { 18 }
    else if x == 19 { 19 }
    else if x == 20 { 20 }
    else { div_proved(100, x) }
}
fn main() -> Int { f(25) }
//| fn f(x: Int) -> Int {
//|     match x { 0 => 0, 1 => 1, 2 => 2, 3 => 3, 4 => 4, 5 => 5, 6 => 6, 7 => 7, 8 => 8, 9 => 9, 10 => 10, 11 => 11, 12 => 12, 13 => 13, 14 => 14, 15 => 15, 16 => 16, 17 => 17, 18 => 18, 19 => 19, 20 => 20, _ => 100 / x }
//| }
//| fn main() -> Int { f(25) }

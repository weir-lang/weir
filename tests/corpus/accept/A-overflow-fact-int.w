// corpus.md §5.W.1 A-overflow-fact-int ✅ R-OverflowFact
// The counter loop on `Int`: `i < n` proves `add_proved(i, 1)` cannot overflow the 64-bit integer, and the sum of 0..5 is 10.
//~ OUTCOME value 10
fn sum(n: Int) -> Int {
    let i = 0;
    let s = 0;
    loop {
        if i < n { s = s +% i; i = add_proved(i, 1) } else { break }
    };
    s
}
fn main() -> Int {
    sum(5)
}

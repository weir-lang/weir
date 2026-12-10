// corpus.md §5.K.47 A-for-literal-bound-typed ✅ R-Conform: an untyped literal bound of a counted `for` takes the other bound's type, whichever side it is on; a bound that only holds a literal (`{ 5 }`) takes the lower bound's
// (kills `src/check/expr.rs:1627:35: replace && with ||` and `src/check/expr.rs:1627:38: delete !` in `Checker<'p>::check_for`) Value 17.
//~ OUTCOME value 17
fn main() -> u32 {
    let n = 3u32;
    let s = 0u32;
    for i in 0..n { s = s +% i; };
    for j in n..5 { s = s +% j; };
    for k in n..{ 5 } { s = s +% k; };
    s
}

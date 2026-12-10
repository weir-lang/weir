// corpus.md §5.W.3 A-ensures-let-ne ✅ R-OverflowFact: `let r = f(3)` under `ensures result != 0` binds `r` equal to the result's ghost, and a disequality holds of a term the constraints make equal to one it is recorded at (clause 3), so `div_proved(100, r)` is accepted as the inline call is (decision 9993; the `ensures` hunt's gap g3)
//~ OUTCOME value 33
fn f(x: usize) -> usize ensures result != 0 { if x == 0usize { 1usize } else { x } }
fn main() -> usize {
    let r = f(3usize);
    div_proved(100usize, r)
}

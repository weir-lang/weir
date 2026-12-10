// corpus.md §5.W.3 A-ensures-ne-joined ✅ R-OverflowFact: `r = f(c)` under `ensures result != 0` binds `r` equal to the result's ghost and records of `r` what the ghost differs from, so the join with the path where `r` stays 1 keeps `r != 0` (R-OverflowFact clauses 3, 6) and `div_proved(100, r)` is accepted
//~ OUTCOME value 100
fn f(x: usize) -> usize ensures result != 0 { if x == 0usize { 1usize } else { x } }
fn g(c: usize) -> usize {
    let r = 1usize;
    if c < 4usize { r = f(c) } else { () };
    div_proved(100usize, r)
}
fn main() -> usize { g(0usize) }

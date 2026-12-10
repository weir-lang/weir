// corpus.md §5.W.3 R-ensures-ne-joined-zero ❌ R-OverflowFact: `r` starts at 0, so on the path where `c < 4` fails it is 0 and the join keeps no `r != 0`: `div_proved(100, r)` is refused; run unchecked with `c = 9` it divides by zero and fires the `fact` monitor
//~ ERROR R-OverflowFact @8
//~ UNCHECKED violation fact
fn f(x: usize) -> usize ensures result != 0 { if x == 0usize { 1usize } else { x } }
fn g(c: usize) -> usize {
    let r = 0usize;
    if c < 4usize { r = f(c) } else { () };
    div_proved(100usize, r)
}
fn main() -> usize { g(9usize) }

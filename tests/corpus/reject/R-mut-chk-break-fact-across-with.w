// corpus.md §5.K.194 R-mut-chk-break-fact-across-with ❌ R-OverflowFact: a `break` out of a `with` inside the loop crosses the `with`'s end, an unknown write (clause 8), so it brings the loop no fact and `sub_proved(x, 1usize)` after the loop is not proved (decision 3886)
// Kills `check_exit_path`'s `d <= len` replaced with `d > len` and `target.0 != OUTER && !crosses_with` with `&&` replaced by `||`, each of which kept the facts at the `break`. Static only: every run leaves with `x >= 1`.
//~ ERROR R-OverflowFact @13
effect E { tail op get() -> Int; }
handler H(n: Int) for E { tail get() { self.n } }
fn f(n: usize) -> usize {
    let x = n;
    loop {
        with h = H(1) {
            if 1usize <= x { break } else { x = 1usize }
        }
    };
    sub_proved(x, 1usize)
}
fn main() -> Int { sat<usize, Int>(f(5usize)) }

// corpus.md §5.K.194 A-mut-chk-break-fact-in-with-body ✅ R-OverflowFact clause 6: a `break` out of a loop that lies inside a `with` body leaves no `with`, so it brings the loop the facts at it: `1 <= x` proves `sub_proved(x, 1usize)` after the loop (decision 3886)
// Kills `check_exit_path`'s `crosses_with` test `target_scope < d && d <= len` with `<` replaced by `<=`, `==` or `>`, or `&&` by `||`, each of which counted the enclosing `with` as crossed and dropped the facts. Value `5 − 1` = 4.
//~ OUTCOME value 4
effect E { tail op get() -> Int; }
handler H(n: Int) for E { tail get() { self.n } }
fn f(n: usize) -> usize {
    with h = H(1) {
        let x = n;
        loop { if 1usize <= x { break } else { x = 1usize } };
        sub_proved(x, 1usize)
    }
}
fn main() -> Int { sat<usize, Int>(f(5usize)) }

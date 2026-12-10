// corpus.md §5.W.3 A-ensures-recursive ✅ R-EnsureFact: a recursive function relies on its own result fact: the `else` branch returns `down(n - 1)`, a call whose result the atom `result <= 10` bounds, so each branch's tail establishes it
// The tail `if` is judged at each branch's tail on its own path: `n` under `n <= 10`, and the recursive call's ghost.
//~ OUTCOME value 3
fn down(n: usize) -> usize ensures result <= 10 {
    if n <= 10usize { n } else { down(sub_proved(n, 1usize)) }
}
fn main() -> usize {
    let a = array_repeat(3usize, 11usize);
    array_get(&a, down(40usize))
}

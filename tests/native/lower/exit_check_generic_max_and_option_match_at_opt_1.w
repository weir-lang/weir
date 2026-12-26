// Exit check 5: at `-O2`, `max<Int>[o](a, b)` with a static `Ord<Int>` handler whose `cmp` is a
// comparison compiles to a compare/select with no call, and `Option<Int>` construction + an
// immediate `match` fold away.
// Replaces tests/native.rs `exit_check_generic_max_and_option_match_at_opt`.
effect Ord<T> { tail op cmp(a: &T, b: &T) -> Int; }
handler IntOrd for Ord<Int> {
    tail cmp(a: &Int, b: &Int) { if *a < *b { 0 -% 1 } else if *a > *b { 1 } else { 0 } }
}
fn max<T: copy>[o: Ord<T>](a: T, b: T) -> T {
    if o.cmp(&a, &b) >= 0 { a } else { b }
}
fn pick(a: Int, b: Int) -> Int {
    with o = IntOrd { max<Int>[o](a, b) }
}
fn main() -> Int {
    if coin() { pick(10, 25) } else { pick(30, 12) }
}

//> outcome: value 30
//> trace:

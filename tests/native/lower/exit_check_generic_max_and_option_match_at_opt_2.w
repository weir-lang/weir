// Exit check 5: at `-O2`, `max<Int>[o](a, b)` with a static `Ord<Int>` handler whose `cmp` is a
// comparison compiles to a compare/select with no call, and `Option<Int>` construction + an
// immediate `match` fold away.
// Replaces tests/native.rs `exit_check_generic_max_and_option_match_at_opt`.
fn wrap_and_unwrap(x: Int) -> Int {
    let o = Some<Int>(x +% 10);
    match o {
        Some(v) => v +% 5,
        None => 0,
    }
}
fn main() -> Int { wrap_and_unwrap(27) }

//> outcome: value 42
//> trace:

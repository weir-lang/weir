// Exit check 3: at `-O2`, a `match` on a local enum of known variant folds to the arm (no `switch`
// remains).
// Replaces tests/native.rs `exit_check_known_variant_match_folds_at_opt`.
enum Opt: forget copy { Full(Int), Empty }
fn step(x: Int) -> Int {
    let o = Full(x +% 10);
    match o {
        Full(v) => v +% 5,
        Empty => 0,
    }
}
fn main() -> Int { step(27) }

//> outcome: value 42
//> trace:

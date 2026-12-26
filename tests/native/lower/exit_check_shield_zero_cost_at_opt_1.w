// Exit check 6:
// Replaces tests/native.rs `exit_check_shield_zero_cost_at_opt`.
fn compute(x: Int, y: Int) -> Int {
    let a = shield { x +% y };
    shield { a +% 10 }
}
fn main() -> Int { compute(15, 17) }

//> outcome: value 42
//> trace:

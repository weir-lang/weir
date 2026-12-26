// Replaces tests/native.rs `main_early_return_outcomes_differential`.
fn main() -> Int { if coin() { return 99 } else { () }; 10 }

//> outcome: value 10
//> trace:

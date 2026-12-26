// Replaces tests/native.rs `main_early_return_outcomes_differential`.
fn main() -> Str { if coin() { return "early" } else { "late" } }

//> outcome: value "late"
//> trace:

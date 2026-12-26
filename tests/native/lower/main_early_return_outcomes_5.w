// Replaces tests/native.rs `main_early_return_outcomes_differential`.
struct S: forget { x: Int }
fn main() -> S { return S { x: 1 } }

//> outcome: value S { .. }
//> trace:

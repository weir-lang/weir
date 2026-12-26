// Replaces tests/native.rs `enum_outcomes_and_arena_boxes_differential`.
enum E: forget copy { A(Int), B }
fn main() -> E { A(42) }

//> outcome: value A(..)
//> trace:

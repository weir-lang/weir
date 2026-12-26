// Replaces tests/native.rs `main_early_return_outcomes_differential`.
fn main() -> Unit { event("before"); return; event("after") }

//> outcome: value ()
//> trace: before

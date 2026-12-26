// Decision 10329:
// Replaces tests/native.rs `main_returning_a_handle_differential`.
fn main[al: Alloc]() -> Arc[heap] Int { arc[al](7) }

//> outcome: value <arc>
//> trace:

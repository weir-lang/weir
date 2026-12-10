// corpus.md §5.M.1 R-fn-returns-closure ❌ R-Escape

// Closures are second-class: a function cannot return one.
//~ ERROR R-Escape @5
fn f() -> fn() -> Unit { || -> Unit { () } }
fn main() -> Unit { () }

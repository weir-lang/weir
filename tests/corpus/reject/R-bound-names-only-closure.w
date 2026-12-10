// corpus.md §5.J R-bound-names-only-closure ❌ R-Residual: a closure that writes to the root `Stdout` is handed to a function within `names only {}`
// `names only {}` admits no op of an instance supplied from outside the extent; the closure `run` is handed runs in `run`'s extent (R-Residual clause 2), and its `write` is charged as `Stdout`, which the closed name set excludes. Its captured `o`'s clause row is not reported again: its atom is.
//~ ERROR R-Residual @7
//~ UNCHECKED violation effect-row
limit nothing = names only {};
fn run(f: fn() -> Int) -> Int within nothing { f() }
fn main[o: Stdout]() -> Int { run(|| -> Int { o.write("x"); 1 }) }

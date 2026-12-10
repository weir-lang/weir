// corpus.md §5.M.1 R-abort-outside-clause ❌ W-Abort

// `abort` exits a `fallible` clause; a function body has no abort exit.
//~ ERROR W-Abort @6
//~ UNCHECKED ill-formed
fn main() -> Int { abort(1) }

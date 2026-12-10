// corpus.md §5.M.4 R-parse-finally-before-clause ❌ PARSE (grammar)

// `finally` comes after every clause (decision 58).
//~ PARSE @6
effect Get { tail op get() -> Int; }
handler H for Get { finally { () } tail get() { 1 } }
fn main() -> Unit { () }

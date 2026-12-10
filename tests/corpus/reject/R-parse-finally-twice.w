// corpus.md §5.M.4 R-parse-finally-twice ❌ PARSE (W-Name)

// A handler has at most one `finally` (decision 58: the first, which may consume linear fields, used to vanish).
//~ PARSE @6
effect Get { tail op get() -> Int; }
handler H for Get { tail get() { 1 } finally { () } finally { () } }
fn main() -> Unit { () }

// corpus.md §5.M.4 R-parse-handler-unknown-attr ❌ PARSE (W-Name)

// A handler attribute is one the grammar names.
//~ PARSE @6
effect Get { tail op get() -> Int; }
handler H for Get zork { tail get() { 1 } }
fn main() -> Unit { () }

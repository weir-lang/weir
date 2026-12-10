// corpus.md §5.W.16 A-const-str ✅ W-Const: a `Str` `const`

// A `Str` is frozen; each use is the same string. Value 5, trace `hello`.
//~ OUTCOME value 5
//~ TRACE hello
const GREETING: Str = "hello";
fn main() -> usize { event(GREETING); str_len(GREETING) }
//| const GREETING: Str = "hello";
//| fn main() -> usize { event(GREETING); GREETING.len() }

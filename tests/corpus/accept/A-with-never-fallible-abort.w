// corpus.md §5.L.14 A-with-never-fallible-abort ✅ A `with` whose body never returns takes its value from a `fallible` clause's `abort`

// A `with` whose body never returns takes its value from a `fallible` clause's `abort`:
// the loop exits only through `abort(x)`, so the `with` is an `Int`.
//~ OUTCOME value 7
effect Fx { fallible op fx(x: Int) -> Int; }
handler Stop for Fx { fallible fx(x: Int) { abort(x) } }
fn main() -> Int { with c = Stop { loop { c.fx(7); } } }
//| handler Stop for Fx { fallible fx(x: Int) { abort(x) } }
//| fn main() -> Int { with c = Stop { loop { c.fx(7); } } }

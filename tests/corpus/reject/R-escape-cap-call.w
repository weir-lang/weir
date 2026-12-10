// corpus.md §5.K.2 R-escape-cap-call ❌ R-Escape

// The escaped closure performs on `lg` after its `with` has ended (ambient).
//~ ERROR R-Escape @8
//~ UNCHECKED violation ambient
effect Log { tail op log(m: Str) -> Unit; }
handler Logger for Log { tail log(m: Str) { event(m) } }
fn main() -> Unit { let f = with lg = Logger { || -> Unit { lg.log("late") } }; f() }
//| let f = with lg = Logger { || -> Unit { lg.log("late") } }; f()

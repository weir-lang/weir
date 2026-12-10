// corpus.md §5.A R-escape-cap ❌ R-Escape

//~ ERROR R-Escape @6
effect Log { tail op log(m: Str) -> Unit; }
handler Logger for Log { tail log(m: Str) { event(m) } }
fn main() -> Unit { let f = with lg = Logger { || -> Unit { lg.log("late") } }; }
//| let f = with lg = logger() { Box::new(|| lg.log("late")) };

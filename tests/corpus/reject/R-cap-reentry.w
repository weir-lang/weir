// corpus.md §5.A R-cap-reentry ❌ R-NoReentry

//~ ERROR R-NoReentry @9
effect Log { tail op log_with(render: fn() -> Str) -> Unit; tail op log(s: Str) -> Unit; }
handler Logger for Log {
    tail log_with(render: fn() -> Str) { event(render()) }
    tail log(s: Str) { event(s) }
}
fn main() -> Unit { with lg = Logger { lg.log_with(|| -> Str { lg.log("inner"); "x" }) } }
//| effect Log { fn log_with(render: impl Fn() -> String); fn log(s: &str); }
//| with lg = logger() { lg.log_with(|| { lg.log("inner"); "x".into() }) }

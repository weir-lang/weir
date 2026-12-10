// corpus.md §5.K.2 A-finally-own-cap ✅ R-With

// `finally` runs before the handler is deactivated, and the `with`'s own capability is in scope there.
//~ OUTCOME value ()
//~ TRACE hi, bye
effect Log { tail op log(m: Str) -> Unit; }
handler Logger for Log { tail log(m: Str) { event(m) } finally[lg] { lg.log("bye") } }
fn main() -> Unit { with lg = Logger { lg.log("hi") } }
//| handler Logger for Log { tail log(m: Str) { event(m) } finally { lg.log("bye") } }

// corpus.md §5.K.4 A-finally-own-op ✅ R-Residual Ops `finally` performs on its own capability are handled there, not residual (R-Residual)


//~ OUTCOME value ()
//~ TRACE tick, tick
effect Tick { tail op tick() -> Unit; }
handler Ticker for Tick { tail tick() { event("tick") } finally[t] { t.tick() } }
fn cb() -> Unit within realtime { with t = Ticker { t.tick() } }
fn main() -> Unit { cb() }
//| effect Tick { tail op tick() -> Unit; }
//| handler Ticker for Tick { tail tick() { event("tick") } finally { t.tick() } }
//| fn cb() -> Unit within realtime { with t = Ticker { t.tick() } }
//| fn main() -> Unit { cb() }

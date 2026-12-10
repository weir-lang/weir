// corpus.md §5.H.4 A-shared-resume ✅ R-Loan (Mode)

//~ OUTCOME value ()
//~ TRACE signal:tick, signal:tick
effect Tick { linear op tick() -> Unit; }
handler Counter[a: Signal] for Tick shared { linear tick() cont k { a.store("tick"); resume k(()) } }
fn main[a: Signal]() -> Unit { with c = Counter[a] { c.tick(); c.tick() } }
//| handler Counter for Tick { recv shared; linear fn tick(&self, k: Cont<(), R>) -> R { self.n.fetch_add(1); k.resume(()) } }

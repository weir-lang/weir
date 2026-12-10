// corpus.md §5.L.3 R-finally-field-live-migrate ❌ R-Bound (decision 120: the R-Migrate need is the bound `io: Io any` of the function that installs the handler)

// `finally` reads `self.c` after it suspends: the field is live at the suspension like a local (migration monitor).
//~ ERROR R-Bound @12
//~ UNCHECKED violation migration
effect Tick { tail op tick() -> Unit; }
handler Ticker[io: Io, fr: Free](c: Rc[_] Int) for Tick {
    tail tick() { event("tick") }
    finally { shield { io.readable() }; let k = self.c; let x = *k; destroy k; () }
}
fn run[io: Io, al: Alloc, fr: Free]() -> Unit { with t = Ticker[io, fr](rc[al](1)) { t.tick() } }
fn main[al: Alloc, fr: Free]() -> Unit { with io = WorkStealing { run[io, al, fr]() } }
//| finally { shield { io.readable() }; let k = self.c; let x = *k; destroy k; () }

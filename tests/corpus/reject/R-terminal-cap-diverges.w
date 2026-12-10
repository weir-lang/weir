// corpus.md §5.K.4 R-terminal-cap-diverges ❌ R-Conform The capability passed to `tick_once` has `diverge` in its clause row (R-Call); Core W reports R-Bound

// --- shared setup ---
fn index[p: Panic](i: Int) -> Int { if i >= 3 { p.panic("oob") } else { i } }
// --- case ---
// Core W reports R-Bound (decision 125): the clauses are checked once, inference narrows the bound that would remove the error, and R-Bound is at the `with` whose capability or body does not satisfy the handler's bounds.
//~ ERROR R-Bound @13
//~ UNCHECKED inconclusive fuel
effect Tick { tail op tick() -> Unit; }
handler Looper for Tick { tail tick() { loop {} } }
fn tick_once[t: Tick]() -> Unit { t.tick() }
handler Spin[f: Fatal, t: Tick] for Panic { terminal panic(m: Str) { tick_once[t](); f.fatal(m) } }
fn main[f: Fatal]() -> Int { with l = Looper { with s = Spin[f, l] { index[s](7) } } }
//| effect Tick { tail op tick() -> Unit; }
//| handler Looper for Tick { tail tick() { loop {} } }
//| fn tick_once[t: Tick]() -> Unit { t.tick() }
//| handler Spin[f: Fatal, t: Tick] for Panic { terminal panic(m: Str) { tick_once[t](); f.fatal(m) } }
//| fn main[f: Fatal]() -> Int { with l = Looper { with s = Spin[f, l] { index[s](7) } } }

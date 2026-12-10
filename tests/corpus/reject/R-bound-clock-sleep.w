// corpus.md §5.J R-bound-clock-sleep ❌ R-Residual: a function within `realtime` sleeps on a `Clock`
// `realtime` admits only A edges, so the body's S edge at `sleep` is outside it (R-Residual clause 5), reported at the op. Unchecked, `effect-row` sees the suspension cross `nap`'s frame.
//~ ERROR R-Residual @7
//~ UNCHECKED violation effect-row
effect Clock { tail op now() -> Int; once op sleep(d: Int) -> Unit; }
handler Fake for Clock { tail now() { 5 } once sleep(d: Int) cont k { resume k(()) } }
fn nap[c: Clock]() -> Int within realtime { c.sleep(1); 1 }
fn main() -> Int { with c = Fake { nap[c]() } }

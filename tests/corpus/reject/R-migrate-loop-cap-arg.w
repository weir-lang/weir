// corpus.md §5.K.14 R-migrate-loop-cap-arg ❌ R-Migrate

// The loop's back edge keeps the non-portable token `h`, used only by the body's last call, live across that call's migrating suspension. (kills `src/check/live.rs:260:50: replace + with - in Walk::expr`)
//~ ERROR R-Migrate @9
//~ UNCHECKED violation migration
effect E { tail op ping() -> Unit; }
handler H(mut n: Int) for E { tail ping() { self.n = self.n +% 1 } }
fn wait[h: E, io: Io]() -> Unit { h.ping(); io.readable() }
fn main() -> Int { with h = H(0) { with io = WorkStealing { loop { wait[h, io]() } } } }
//| fn wait[h: E, io: Io]() -> Unit { h.ping(); io.readable() }
//| fn main() -> Int { with h = H(0) { with io = WorkStealing { loop { wait[h, io]() } } } }

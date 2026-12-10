// corpus.md §5.K.14 A-migrate-branch-cap-arg ✅ A capability argument is used at the call, not after it

// the non-portable token `h` is not held across the migrating call in an `if` branch (R-Migrate). (kills `src/check/live.rs:228:44: replace + with - in Walk::expr`) A capability argument is used at the call, not after it: the non-portable token `h` is not held across `wait`'s migrating suspension in an `if` branch (R-Migrate).
//~ OUTCOME value 1
effect E { tail op ping() -> Unit; }
handler H(mut n: Int) for E { tail ping() { self.n = self.n +% 1 } }
fn wait[h: E, io: Io]() -> Unit { h.ping(); io.readable() }
fn main() -> Int { with h = H(0) { with io = WorkStealing { if coin() { wait[h, io]() } else { () }; 1 } } }
//| fn wait[h: E, io: Io]() -> Unit { h.ping(); io.readable() }
//| fn main() -> Int { with h = H(0) { with io = WorkStealing { if coin() { wait[h, io]() } else { () }; 1 } } }

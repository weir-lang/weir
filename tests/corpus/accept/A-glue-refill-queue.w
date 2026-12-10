// corpus.md §5.S.1 A-glue-refill-queue ✅ Drop glue moves `self.q` out and refills it with `queue()`

// only a store into a handler's state needs an owned value. Value (). (kills `&&` → `||` in `check_assign`'s self-store owner check) Drop glue may refill its own `self.q` with a fresh queue: only a store into a handler's state needs an owned value (R-ContCapture, Owners).
//~ OUTCOME value ()
struct D: destruct { q: Queue[Unit, once] } drop { let q = self.q; drop_empty(q); self.q = queue(); drop_empty(self.q) }
fn main() -> Unit { let d = D { q: queue() }; destroy d }

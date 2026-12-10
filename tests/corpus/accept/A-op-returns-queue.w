// corpus.md §5.K.14 A-op-returns-queue ✅ `tail op mk() -> Queue[Unit, once]` returning `queue()`

// the perform site's result is foreign, so it is dropped empty (decision 145; was W-ContLocal before it). Value (). An op whose result type may hold a continuation: at the perform site the queue is foreign, so `m.mk()`'s result can be dropped empty but never resumed or pushed into owned storage (R-ContCapture, Owners).
//~ OUTCOME value ()
effect Mk { tail op mk() -> Queue[Unit, once]; }
handler H for Mk { tail mk() { queue() } }
fn main() -> Unit { with m = H { let q = m.mk(); drop_empty(q) } }
//| effect Mk { tail op mk() -> Queue[Unit, once]; }
//| handler H for Mk { tail mk() { queue() } }
//| fn main() -> Unit { with m = H { let q = m.mk(); drop_empty(q) } }

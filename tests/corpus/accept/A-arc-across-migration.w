// corpus.md §5.D.2 A-arc-across-migration ✅ An `Arc` held across a migrating suspension is read after it (R-Migrate; decision 775)
// Neighbour of R-migrate-rc-moved: an `Arc` of a portable payload is portable, so `WorkStealing` may resume the task on another worker with `r` live. Value 1; the executor's cancellation path halts.
//~ OUTCOME value 1
fn main[alloc: Alloc, fr: Free]() -> Int { with io = WorkStealing { let r = arc[alloc](1); io.readable() on_abort { destroy r }; let v = *r; destroy r; v } }
//| fn main() -> Int with Alloc { with io = WorkStealing { let r = arc(1); io.readable(); *r } }

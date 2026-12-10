// corpus.md §5.F A-single-thread-rc ✅ policy `any`

// --- shared setup ---
fn helper[io: Io, alloc: Alloc, fr: Free]() -> Unit { let c = rc[alloc](1); io.readable() on_abort { destroy c }; let x = *c; destroy c; () }
// --- case ---
// `helper` holds an `Rc` across `io.readable()`, which `LocalExecutor` never moves to another thread. Vehicle: `main` calls `helper` directly (was a `Nursery` child; the `Spawn` stack is gone).
//~ OUTCOME value ()
fn main[alloc: Alloc, fr: Free]() -> Unit {
    with io = LocalExecutor { helper[io, alloc, fr]() }
}
//| with local_executor() { with n = nursery() { n.spawn(|| helper()) } }

// corpus.md §5.L.3 R-pending-with-result-migrate ❌ R-Migrate, W-ExplicitDrop
//~ ERROR R-Migrate @10
//~ ERROR W-ExplicitDrop @10
// The body's result `rc[alloc](1)` is held while `finally` suspends on a migrating executor (migration monitor). The body's result `rc[alloc](1)` is held while `finally` suspends on a migrating executor, then read on the other thread. Its `finally` may also abort while the needs-drop result is live and unguarded (W-ExplicitDrop).
//~ UNCHECKED violation migration
effect E { tail op ping() -> Unit; }
handler H[io: Io] for E { tail ping() { () } finally { io.readable() } }
fn main[alloc: Alloc, fr: Free]() -> Int {
    with io = WorkStealing {
        let r = with h = H[io] { rc[alloc](1) };
        let v = *r; destroy r; v
    }
}
//| handler H[io: Io] for E { tail ping() { () } finally { io.readable() } }
//| with io = WorkStealing { let r = with h = H[io] { rc[alloc](1) }; let v = *r; destroy r; v }

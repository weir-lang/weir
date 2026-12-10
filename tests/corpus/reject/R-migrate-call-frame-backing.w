// corpus.md §5.F R-migrate-call-frame-backing ❌ R-Migrate: a suspending call on a call-graph cycle has its callee's frame from an exclusive allocator and moves the task, so the chunk goes back on another thread
// `rec`'s recursive call suspends, so its frame is a chunk of the `Alloc` it is supplied for `al` (R-FrameAlloc clause 5), given back where it returns; it suspends under `WorkStealing`, so it returns on another thread and gives the chunk back through `c.free` there (migration monitor, on a checked run: an unchecked run takes no clause-5 chunk, R-FrameAlloc *Gap*, so the witness is the accepted run of spikes/migrate-frame/call-frame.w at master). The call holds the `Free` of that chunk across `io`'s migration (R-Migrate clause 2), which `rec`'s interface hands to its callers (held frames, clause 5): `main` supplies `WorkStealing` for `io` and the exclusive `Count` for `al` (decision 6600).
//~ ERROR R-Migrate @11
handler Count[up: Alloc](mut n: Int) for Alloc region up {
    tail alloc(l: Layout) { self.n = self.n +% 1; up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn rec[io: Io, al: Alloc](n: Int) -> Unit { if n > 0 { rec[io, al](n -% 1); io.readable() } else { io.readable() } }
fn main[al: Alloc]() -> Int {
    with c = Count[al](0) { with io = WorkStealing { rec[io, c](2) } };
    0
}

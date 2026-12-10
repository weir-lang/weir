// corpus.md §5.F R-migrate-owner-excl-backing ❌ R-Migrate: the task holds an arena over the exclusive `Trace` across `hop()`, which may move it, and allocates through the arena on the thread it moved to Its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// As R-spawn-owner-excl-backing with a migration instead of a child (decision 660): `forget s` releases nothing, so no later use of `t` is left behind (R-arena-release-after-migrate), but the allocation after `hop()` enters `t` through `s`. Migration monitor.
//~ ERROR R-Migrate @10
//~ UNCHECKED violation migration
handler Trace[up: Alloc](tag: Int) for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn hop[mv: Io]() -> Unit { shield { mv.readable() } }
fn main[al: Alloc]() -> Int { with mv = WorkStealing {
    with t = Trace[al](0) {
        let s = arena[t]();
        hop[mv]();
        with s { let f = alloc_raw<Int>[s.alloc](140000usize); () };
        forget s;
        1
    }
} }

// corpus.md §5.F R-migrate-clause-frame-callback ❌ R-Migrate: R-migrate-clause-frame-backing's clause frame held across a callback parameter's call, whose closure moves the task Its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// The body's second `yield_` runs `Twice`'s clause again above the first, in a chunk of the exclusive `c` (R-FrameAlloc clause 6); then the body calls `cb`, and the closure `main` passes calls `hop`, which moves the task, so the inner clause returns on another thread and gives its chunk back through `c.free` there. The `with` holds that `Free` across its body's own moves (decision 6600) and, for the moves of the callbacks its body runs, in their pins (R-Migrate clauses 2 and 7, decision 9331).
//~ ERROR R-Migrate @21
//~ UNCHECKED violation migration
handler Count[up: Alloc](mut n: Int) for Alloc region up {
    tail alloc(l: Layout) { self.n = self.n +% 1; up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn hop[mv: Io]() -> Unit { shield { mv.readable() } }
effect Yield { once op yield_(v: Int) -> Unit; }
handler Twice[al: Alloc](mut n: Int) for Yield {
    once yield_(v: Int) cont k { self.n = self.n +% v; resume k(()); () }
}
fn u[al: Alloc](cb: fn() -> Unit) -> Unit {
    with c = Count[al](0) {
        with s = Twice[c](0) { s.yield_(1); s.yield_(2); cb() }
    }
}
fn main[al: Alloc]() -> Int { with mv = WorkStealing {
    u[al](|| -> Unit { hop[mv]() });
    0
} }

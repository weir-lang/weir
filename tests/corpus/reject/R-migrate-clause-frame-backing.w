// corpus.md §5.F R-migrate-clause-frame-backing ❌ R-Migrate: a clause run in a frame chunk of an exclusive allocator resumes a body that moves the task, so the clause returns, and gives the chunk back, on another thread Its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// `yield_` resumes outside its tail position, so the body's second `yield_` runs the clause again above the first, in a chunk of `Twice`'s `al`, here the exclusive `Count` (R-FrameAlloc clause 6); the body then calls `hop`, which moves the task, and the inner clause returns on another thread, giving its chunk back through `c.free` there (migration monitor). The nested run holds the `Free` of its frame chunk across its `resume` (R-Migrate clause 2), which `Twice`'s facts hand to each `with` (held frames, clause 5): this body names `s` twice and moves the task, and `c` is exclusive (decision 6600).
//~ ERROR R-Migrate @16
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
fn main[al: Alloc]() -> Int { with mv = WorkStealing {
    with c = Count[al](0) { with s = Twice[c](0) { s.yield_(1); s.yield_(2); hop[mv]() } };
    0
} }

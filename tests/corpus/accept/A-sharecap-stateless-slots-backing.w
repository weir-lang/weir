// corpus.md §5.L.6 A-sharecap-stateless-slots-backing ✅ R-ShareCap: R-framealloc-slots-excl-backing with its handler stateless: the token of a handler with no fields is portable, so a `Slots` table may take task frames through it on any worker (R-FrameAlloc, R-Spawn) (decision 6125)
// R-framealloc-slots-excl-backing's program before decision 6125, whose rejection rested on the exclusive receiver alone: the handler declares no fields, so R-ShareCap clause 1 judges its token as a `shared` one's, and the run time enters it with no receiver loan or creating thread. R-framealloc-slots-excl-backing keeps the rejection with a field.
//~ OUTCOME value 0
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Pool[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
            }
        };
        slot_drop(self.s)
    }
}
handler Bump[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[th: Threads, al: Alloc]() -> Int {
    with b = Bump[al] {
        with ex = Pool[th](slots[b]()) {
            ex.spawn(|| -> Unit { ex.spawn(|| -> Unit { event("inner") }); event("outer") });
            ex.spawn(|| -> Unit { ex.spawn(|| -> Unit { event("inner") }); event("outer") })
        }
    };
    0
}

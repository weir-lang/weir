// corpus.md §5.F A-migrate-clause-frame-callback-owner ✅ R-migrate-clause-frame-callback's neighbour over an arena owner's `alloc`, whose `free` is portable
// The nested clause run's frame is a chunk of `ar.alloc`, an owner's, whose `free` may go to another thread, so the `with` pins nothing on `cb` (R-ShareCap clause 2; R-Migrate clauses 2 and 7, decision 9331). Found by the mutation pass (`owner_token` in `check_with`).
fn hop() -> Unit { with w = WorkStealing { w.readable() } }
effect Yield { once op yield_(v: Int) -> Unit; }
handler Twice[al: Alloc](mut n: Int) for Yield {
    once yield_(v: Int) cont k { self.n = self.n +% v; resume k(()); () }
}
fn u[al: Alloc](cb: fn() -> Unit) -> Unit {
    let ar = arena[al]();
    with ar { with s = Twice[ar.alloc](0) { s.yield_(1); s.yield_(2); cb() } };
    destroy ar
}
fn main[al: Alloc]() -> Int {
    u[al](|| -> Unit { hop() });
    0
}

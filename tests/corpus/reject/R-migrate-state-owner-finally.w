// corpus.md §5.K.13 R-migrate-state-owner-finally ❌ R-Migrate
// The move is inside the holder's own `finally`, which the `with`'s exit runs before it releases the state: `KW`'s waits on `WorkStealing`, `KM`'s performs a `migrate()`ing op of its capability parameter (a third form, a clause starting a pending `Nursery` child, went with the `Spawn` stack in round r13000). In the `finally` the field it still owns is released after the point (R-Migrate clause 5), so each `viaX` holds its parameter and each `tN`'s call is refused (decision 8290; the first form was found landing the fix, spikes/r8100-mig-hole/finding/). Migration monitor.
//~ ERROR R-Migrate @21
//~ UNCHECKED violation migration
struct P: forget copy { x: Int }
effect E { tail op e() -> Unit; }
handler K(o: Arena) for E { tail e() { () } }
fn wait() -> Unit { with io = WorkStealing { io.readable() } }
handler Ex[up: Alloc](mut n: Int) for Alloc region up {
    tail alloc(l: Layout) { self.n = self.n +% 1; up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
effect Hop { linear op step() -> Unit; }
handler HopH for Hop shared strict { linear step() cont k { migrate(); resume k(()) } }
handler KW(o: Arena) for E { tail e() { () } finally { wait() } }
handler KM[h: Hop](o: Arena) for E { tail e() { () } finally { h.step() } }
fn viawait(o: Arena) -> Int { with k = KW(o) { 1 } }
fn viamig[h: Hop](o: Arena) -> Int { with k = KM[h](o) { 1 } }
fn t1[al: Alloc]() -> Int { with b = Ex[al](0) { let o = arena[b](); let q = alloc_ref(o, P { x: 1 }); viawait(o) } }
fn t2[al: Alloc]() -> Int { with io = WorkStealing { with h = HopH { with b = Ex[al](0) { let o = arena[b](); let q = alloc_ref(o, P { x: 1 }); viamig[h](o) } } } }
fn main[al: Alloc]() -> Int { t1[al]() +% t2[al]() }

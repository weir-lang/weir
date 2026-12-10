// corpus.md §5.K.13 R-migrate-state-owner-routes ❌ R-Migrate
// Each way the task moves inside a `with` whose state holds a handed arena: `K2`'s `once` clause waits (`viaclause`), a capability parameter's clause `migrate()`s (`viamig`), an abort past the `with` after the move (`viaabort`), a callback that waits (`viacb`). Every exit of the `with` releases the state after the move, so each call handing over the arena is refused, one per `tN`, each the tail of its backing's `with` (as one statement of a longer `main`, the moving task would also hold `b`'s token, which the base already refused). Decision 8290; a sixth way, a pending `Nursery` child's start, went with the `Spawn` stack in round r13000. Migration monitor.
//~ ERROR R-Migrate @25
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
effect E2 { once op e() -> Unit; }
handler K2(o: Arena) for E2 { once e() cont c { wait(); resume c(()) } }
effect Hop { linear op step() -> Unit; }
handler HopH for Hop shared strict { linear step() cont k { migrate(); resume k(()) } }
effect F { raise op fail() -> Int; }
handler Fl for F { raise fail() { 0 } }
fn viaclause(o: Arena) -> Int { with k = K2(o) { k.e(); 1 } }
fn viamig[h: Hop](o: Arena) -> Int { with k = K(o) { h.step(); 1 } }
fn viaabort(o: Arena) -> Int { with f = Fl { with k = K(o) { wait(); f.fail() } } }
fn viacb(o: Arena, cb: fn() -> Unit) -> Int { with k = K(o) { cb(); 1 } }
fn t1[al: Alloc]() -> Int { with b = Ex[al](0) { let o = arena[b](); let q = alloc_ref(o, P { x: 1 }); viaclause(o) } }
fn t2[al: Alloc]() -> Int { with io = WorkStealing { with h = HopH { with b = Ex[al](0) { let o = arena[b](); let q = alloc_ref(o, P { x: 1 }); viamig[h](o) } } } }
fn t4[al: Alloc]() -> Int { with b = Ex[al](0) { let o = arena[b](); let q = alloc_ref(o, P { x: 1 }); viaabort(o) } }
fn t5[al: Alloc]() -> Int { with b = Ex[al](0) { let o = arena[b](); let q = alloc_ref(o, P { x: 1 }); viacb(o, || -> Unit { wait(); () }) } }
fn main[al: Alloc]() -> Int { t1[al]() +% t2[al]() +% t4[al]() +% t5[al]() }

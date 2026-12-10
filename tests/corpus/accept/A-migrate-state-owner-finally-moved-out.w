// corpus.md §5.O.5 A-migrate-state-owner-finally-moved-out ✅ R-migrate-state-owner-finally's `KW` moving its arena out to a callee, which releases it, before it waits: the exit has nothing of the state left to release after the move
// `KW`'s `finally` moves `self.o` into `x` and hands it to `give`, which releases it there, before `wait()`; the field is no longer owned at the point, so it is no owner released past it and `main`'s call is accepted (decision 8290).
//~ OUTCOME value 1
struct P: forget copy { x: Int }
effect E { tail op e() -> Unit; }
handler K(o: Arena) for E { tail e() { () } }
fn wait() -> Unit { with io = WorkStealing { io.readable() } }
handler Ex[up: Alloc](mut n: Int) for Alloc region up {
    tail alloc(l: Layout) { self.n = self.n +% 1; up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn give(a: Arena) -> Unit { () }
handler KW(o: Arena) for E { tail e() { () } finally { let x = self.o; give(x); wait() } }
fn mid(o: Arena) -> Int { with k = KW(o) { 1 } }
fn main[al: Alloc]() -> Int {
    with b = Ex[al](0) { let o = arena[b](); let q = alloc_ref(o, P { x: 1 }); mid(o) }
}

// corpus.md §5.O.5 A-migrate-state-owner-finally-shared ✅ R-migrate-state-owner-finally's `KW` over a `shared` allocator: the state's release after the `finally`'s move may run on any thread
// `KW`'s `finally` waits before the exit releases the arena, as in R-migrate-state-owner-finally, but `Sh` is `shared`, so the held parameter's backing may move and `main`'s call is accepted (decision 8290).
//~ OUTCOME value 1
struct P: forget copy { x: Int }
effect E { tail op e() -> Unit; }
handler K(o: Arena) for E { tail e() { () } }
fn wait() -> Unit { with io = WorkStealing { io.readable() } }
handler Sh[up: Alloc] for Alloc shared region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
handler KW(o: Arena) for E { tail e() { () } finally { wait() } }
fn mid(o: Arena) -> Int { with k = KW(o) { 1 } }
fn main[al: Alloc]() -> Int {
    with b = Sh[al] { let o = arena[b](); let q = alloc_ref(o, P { x: 1 }); mid(o) }
}

// corpus.md §5.O.5 A-migrate-state-owner-shared-backing ✅ R-migrate-state-owner-param over a `shared` allocator: its instance may be used from any thread, so the state's release after the move is sound
// The `with`'s state releases the arena after `wait()`, as in R-migrate-state-owner-param, but `Sh` is `shared`: the held parameter's backing may move, so `main`'s call is accepted (decision 8290).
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
fn mid(o: Arena) -> Int { with k = K(o) { wait(); 1 } }
fn main[al: Alloc]() -> Int {
    with b = Sh[al] { let o = arena[b](); let q = alloc_ref(o, P { x: 1 }); mid(o) }
}

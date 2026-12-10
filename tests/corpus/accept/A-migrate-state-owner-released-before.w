// corpus.md §5.O.5 A-migrate-state-owner-released-before ✅ R-migrate-state-owner-param with `wait()` after the `with`: its exit releases the arena before the move, so no state holds it across
// `mid`'s `with` ends, releasing `K`'s state and the arena with it, before `wait()` moves the task; nothing `mid` releases later reaches `Ex`, so `main`'s call is accepted (decision 8290). With `wait()` before the `with` instead, the parameter itself is held across the move and refused, as at the base.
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
fn mid(o: Arena) -> Int { let v = with k = K(o) { 1 }; wait(); v }
fn main[al: Alloc]() -> Int {
    with b = Ex[al](0) { let o = arena[b](); let q = alloc_ref(o, P { x: 1 }); mid(o) }
}

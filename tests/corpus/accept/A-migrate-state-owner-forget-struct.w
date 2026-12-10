// corpus.md §5.O.5 A-migrate-state-owner-forget-struct ✅ the handed arena inside a `forget` struct in the state: the exit drops the struct without releasing the arena, so nothing reaches `Ex` after the move
// `K`'s field is a `forget` struct holding the arena; `releases` does not count it, so the state is no owner released past `wait()` and `main`'s call is accepted, quiet under the monitors (decision 8290; the precision the kernel candidate K lost, docs/research/migrate-held-kernel.md).
//~ OUTCOME value 1
struct P: forget copy { x: Int }
struct D: forget { a: Arena }
effect E { tail op e() -> Unit; }
handler K(d: D) for E { tail e() { () } }
fn wait() -> Unit { with io = WorkStealing { io.readable() } }
handler Ex[up: Alloc](mut n: Int) for Alloc region up {
    tail alloc(l: Layout) { self.n = self.n +% 1; up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn mid(o: Arena) -> Int { with k = K(D { a: o }) { wait(); 1 } }
fn main[al: Alloc]() -> Int {
    with b = Ex[al](0) { let o = arena[b](); let q = alloc_ref(o, P { x: 1 }); mid(o) }
}

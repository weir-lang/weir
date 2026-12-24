// corpus.md §5.O.5 A-migrate-state-owner-forget-struct-before ✅ R-Migrate: the arena in a `forget` struct in the state goes back through `Ex` before the task moves
// What to write instead of R-migrate-state-owner-forget-struct: the `with` holding the struct ends, and releases its arena, before `wait()` (decision 15980).
//~ OUTCOME value 1
struct P: forget copy { x: Int }
struct D: forget { a: Arena }
effect E { tail op e() -> Unit; }
handler K(d: D) for E { tail e() { () } }
fn wait[mv: Io]() -> Unit { shield { mv.readable() } }
handler Ex[up: Alloc](mut n: Int) for Alloc region up {
    tail alloc(l: Layout) { self.n = self.n +% 1; up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn mid[mv: Io](o: Arena) -> Int { let n = with k = K(D { a: o }) { k.e(); 1 }; wait[mv](); n }
fn main[al: Alloc]() -> Int { with mv = WorkStealing {
    with b = Ex[al](0) { let o = arena[b](); let q = alloc_ref(o, P { x: 1 }); mid[mv](o) }
} }

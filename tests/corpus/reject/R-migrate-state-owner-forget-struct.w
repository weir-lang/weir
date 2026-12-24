// corpus.md §5.O.5 R-migrate-state-owner-forget-struct ❌ R-Migrate: the handed arena inside a `forget` struct in the state: the exit drops the struct, which releases the arena through `Ex` after the move
// Accepted while neither the interpreter nor native code released an owner a struct, enum or array holds, though R-Owner clause 10 says code dropping a value holding one releases it (decision 15980; the accept case of decision 8290, its vehicle now `main`'s). `K`'s state is an owner released past `wait()`, as in R-migrate-state-owner-param. A-migrate-state-owner-forget-struct-before ends the `with` first.
//~ ERROR R-Migrate @17
//~ UNCHECKED violation migration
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
fn mid[mv: Io](o: Arena) -> Int { with k = K(D { a: o }) { wait[mv](); 1 } }
fn main[al: Alloc]() -> Int { with mv = WorkStealing {
    with b = Ex[al](0) { let o = arena[b](); let q = alloc_ref(o, P { x: 1 }); mid[mv](o) }
} }

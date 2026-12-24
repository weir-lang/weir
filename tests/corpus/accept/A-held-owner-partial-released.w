// corpus.md §5.K.4 A-held-owner-partial-released ✅ R-Init: the arena field of a struct never initialised whole goes back where its scope ends, beside a field that must be destroyed and was never set
// Decision 15985. `D` is `destruct`: no drop runs for it, only the release of what is there.
//~ OUTCOME value 1
//~ TRACE part, free, glue, free
struct Q: forget copy { x: Int }
struct Op: forget { a: Arena, n: Int }
handler Bk[up: Alloc](n: Str) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { event(self.n); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn mk[b: Alloc]() -> Arena { let a = arena[b](); let r = alloc_ref(a, Q { x: 1 }); a }
struct D: destruct { o: Op, b: Box[home] Q }
fn main[al: Alloc]() -> Int { with t = Bk[al]("free") {
    { let u: Op = uninit; u.a = mk[t](); event("part") };
    { let d: D = uninit; d.o = Op { a: mk[t](), n: 1 }; event("glue") };
    1
} }

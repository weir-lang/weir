// corpus.md §5.K.4 A-held-owner-release-order ✅ R-Escape: R-held-owner-release-order's neighbour: the slot declared after the arena its contents lie in goes first
// Decision 15985. Each `free` is traced: the held arena's chunk lies in `a`, whose own goes back last.
//~ OUTCOME value 0
//~ TRACE end, free
struct Q: forget copy { x: Int }
handler Bk[up: Alloc](n: Str) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { event(self.n); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn main[al: Alloc]() -> Int { with t = Bk[al]("free") {
    let a = arena[t]();
    let k = None<Arena>();
    with a { let b = arena[a.alloc](); let r = alloc_ref(b, Q { x: 1 }); k = Some<Arena>(b) };
    if coin() { return 1 } else { () };
    event("end");
    0
} }

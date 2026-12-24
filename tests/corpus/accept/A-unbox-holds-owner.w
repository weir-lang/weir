// corpus.md §5.K.4 A-unbox-holds-owner ✅ R-Owner: a boxed struct holding an arena taken out of its box: later boxes in the box's region are still freed
// Native code took the box's region for the arena's own, so a box destroyed after it was never freed (decision 15985).
//~ OUTCOME value 1
//~ TRACE free, free
struct Q: forget copy { x: Int }
struct Op: forget { a: Arena, n: Int }
handler Bk[up: Alloc](n: Str) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { event(self.n); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn main[al: Alloc]() -> Int { with t = Bk[al]("free") {
    let b = new[t] (Op { a: arena[t](), n: 1 });
    let o = unbox(b);
    let c = new[t] Q { x: 2 };
    destroy c;
    o.n
} }

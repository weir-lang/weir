// corpus.md §5.K.13 A-with-after-early-return ✅ R-Escape: a `return` before two `with`s crosses neither: the inner one's state, over the outer's allocator, is no concern of it
// The end of a `with` ran its exit on every `return` recorded so far, those taken before it was entered too, and found the outer instance ended there (decision 15985). A `Mutex` of an arena was refused alike.
//~ OUTCOME value 1
struct Op: forget { a: Arena, n: Int }
effect E { tail op e() -> Int; }
handler K(o: Op) for E { tail e() { 1 } }
handler Bk[up: Alloc](n: Str) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { event(self.n); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn f[al: Alloc]() -> Int {
    if coin() { return 3 } else { () };
    with b = Bk[al]("free") { with k = K(Op { a: arena[b](), n: 6 }) { k.e() } }
}
fn main[al: Alloc]() -> Int { f[al]() }

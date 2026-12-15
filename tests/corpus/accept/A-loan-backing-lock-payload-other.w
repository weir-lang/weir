// corpus.md §5.K.168 A-loan-backing-lock-payload-other ✅ R-loan-backing-lock-payload's neighbour: the arena's backing peeks another instance
// Decision 3625.
//~ EVERY value 2
effect Peek { tail op peek() -> &Int; }
handler P(n: Int, mut b: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct V: forget copy { x: Int }

fn g[p: Peek, l: Lock](m: &Mutex[Arena]) -> Int { let q = p.peek(); let n = l.with_lock(m, |c: &mut Arena| -> Int { let r = alloc_ref(*c, V { x: 1 }); r.x }); n +% *q }
fn main[al: Alloc, l: Lock]() -> Int { with p = P(1, 0) { with p2 = P(2, 0) { with t = Tr[al, p2] { let m = mutex(arena[t]()); let n = g[p, l](&m); destroy m; n } } } }

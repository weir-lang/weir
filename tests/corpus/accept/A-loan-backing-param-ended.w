// corpus.md §5.K.155 A-loan-backing-param-ended ✅ R-loan-backing-param's neighbour: the borrow ended before the backing runs, or the arena is over the root's `Alloc`, or `T = Int`
// Decision 2961. `ended` reads `*q` before destroying the arena; `drops`, `performs` and `calls` keep `q` across arenas over `al`, whose backing enters no instance; `generic<Int>` brings no backing (value 5).
//~ OUTCOME value 5
effect Peek { tail op peek() -> &Int; }
handler P(n: Int, mut b: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Use { tail op u(x: Arena) -> Unit; }
handler DU for Use { tail u(x: Arena) { destroy x } }
fn drops[p: Peek](x: Arena) -> Int { let q = p.peek(); destroy x; *q }
fn ended[p: Peek](x: Arena) -> Int { let q = p.peek(); let n = *q; destroy x; n }
fn generic<T>[p: Peek](x: T) -> Int { let q = p.peek(); destroy x; *q }
fn performs[p: Peek, c: Use](x: Arena) -> Int { let q = p.peek(); c.u(x); *q }
fn calls[p: Peek](x: Arena, k: fn(Arena) -> Unit) -> Int { let q = p.peek(); k(x); *q }
fn main[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let a1 = arena[t](); with a1 { let b = rc[a1.alloc](5); destroy b };
        let n1 = ended[p](a1);
        let a2 = arena[al](); with a2 { let b = rc[a2.alloc](5); destroy b };
        let n2 = drops[p](a2);
        let n3 = generic<Int>[p](1);
        let n4 = with c = DU { performs[p, c](arena[al]()) };
        let n5 = calls[p](arena[al](), |y: Arena| -> Unit { destroy y });
        n1 +% n2 +% n3 +% n4 +% n5
    } }
}

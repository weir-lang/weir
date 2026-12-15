// corpus.md §5.K.155 A-loan-generic-hands-owner-ended ✅ R-loan-generic-hands-owner's neighbour: the borrow ended before the call, or the call at `T = Int`
// Decision 2905. `ended` reads `*r` before handing the arena to `poke`; `ints` keeps `r` across `poke<Int>` and `poke3<Int>`, whose `T` brings no backing (value 5).
//~ OUTCOME value 5
effect Peek { tail op peek() -> &Int; }
handler P(n: Int, mut b: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Use<Self_> { tail op use_(x: Self_) -> Self_; }
handler UA for Use<Arena> { tail use_(x: Arena) { with x { let b = rc[x.alloc](5); destroy b }; x } }
canon Use<Arena> = UA;
handler UI for Use<Int> { tail use_(x: Int) { x +% 1 } }
canon Use<Int> = UI;
fn poke<T: canon(Use)>(x: T) -> T { with h = canon Use<T> { h.use_(x) } }
fn poke3<T>(x: T, g: fn(T) -> Int) -> Int { g(x) }
fn ended[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let a = arena[t]();
        let r = p.peek();
        let n = *r;
        let a2 = poke<Arena>(a);
        destroy a2;
        n
    } }
}
fn ints[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let r = p.peek();
        let m = poke<Int>(1);
        let z = poke3<Int>(m, |x: Int| -> Int { x +% 1 });
        z +% *r
    } }
}
fn main[al: Alloc]() -> Int { ended[al]() +% ints[al]() }

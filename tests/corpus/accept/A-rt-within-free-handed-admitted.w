// corpus.md §5.E A-rt-within-free-handed-admitted ✅ an arena handed in is released inside a limit that admits its backing's row, and in a function within it
// Neighbour of R-rt-within-free-handed-owner: `bounded`'s limit admits the backing `Loud`'s atom and clause row `{Alloc, Stdout}`, which its caller sees and holds there (R-BoundSupply clause 2), and `block` releases its arena outside its block (decision 6301).
//~ OUTCOME value 0
struct Q: forget { x: Int }
handler Loud[up: Alloc, o: Stdout]() for Alloc shared region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(p: Mem[_]) { o.write("free\n"); up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn block(s: Arena) -> Int {
    destroy s;
    within names only {Free} { 0 }
}
fn bounded(s: Arena) -> Int within names only {Free, Alloc, Stdout} {
    destroy s;
    0
}
fn main[al: Alloc, o: Stdout]() -> Int {
    with b = Loud[al, o]() {
        let a = arena[b]();
        with a { let v = new[a.alloc] Q { x: 1 }; forget v };
        let c = arena[b]();
        with c { let v = new[c.alloc] Q { x: 2 }; forget v };
        block(a) +% bounded(c)
    }
}

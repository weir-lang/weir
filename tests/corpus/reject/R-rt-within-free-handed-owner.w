// corpus.md §5.E R-rt-within-free-handed-owner ❌ R-BoundSupply: an owner handed in is released inside a limit admitting `Free` alone, its backing's `free` writing to `Stdout`
// Releasing an owner whose backing is out of view charges `Free` (R-Owner clause 7), which `names only {Free}` admits, but runs the backing's `free` clause, whose row the limit does not hold: the backing is carried to the limit whatever its names admit of `Alloc`, by a block in a function or a `finally` that was handed the owner (R-BoundSupply clauses 4, 7) and by a call of a limited function (clause 2), which sees the backing (decision 6301).
//~ ERROR R-BoundSupply @14
//~ ERROR R-BoundSupply @24
//~ ERROR R-BoundSupply @33
//~ UNCHECKED violation effect-row
struct Q: forget { x: Int }
handler Loud[up: Alloc, o: Stdout]() for Alloc shared region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(p: Mem[_]) { o.write("free"); up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn block(s: Arena) -> Int {
    within names only {Free} { destroy s };
    0
}
fn bounded(s: Arena) -> Int within names only {Free} {
    destroy s;
    0
}
effect Nop { tail op nop() -> Unit; }
handler Keep(p: Pool) for Nop {
    tail nop() { let g = gen_new(self.p, 1); () }
    finally { let n = self.p; within names only {Free} { destroy n } }
}
fn main[al: Alloc, o: Stdout]() -> Int {
    with b = Loud[al, o]() {
        let a = arena[b]();
        with a { let v = new[a.alloc] Q { x: 1 }; forget v };
        let c = arena[b]();
        with c { let v = new[c.alloc] Q { x: 2 }; forget v };
        with t = Keep(pool[b]()) { t.nop() };
        block(a) +% bounded(c)
    }
}

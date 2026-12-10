// corpus.md §5.L.3 R-new-abort-linear ❌ R-Bound

// A linear value has no destructor, so an aborting allocation cannot destroy the value `new` allocates for: it stays pending, and no guard covers it. `mk`'s inferred bound needs `a.alloc: tail`, which `Refuse` does not satisfy (linear monitor: the aborted allocation destroys `P`) (R-Edge clause 2, decision 451).
//~ ERROR R-Bound @11
//~ UNCHECKED violation linear
struct L: linear { x: Int }
struct P: linear { a: L }
handler Refuse for Alloc { fallible alloc(l: Layout) { abort(0) } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn mk[a: Alloc](l: L) -> Box[_] P { new[a] P { a: l } }
fn main() -> Int {
    with a = Refuse { let b = mk[a](L { x: 1 }); loop {} }
}

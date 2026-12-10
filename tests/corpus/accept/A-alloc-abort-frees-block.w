// corpus.md §5.W.2 A-alloc-abort-frees-block ✅ R-Edge, R-Linear: a fallible `alloc` that took a block from its backing gives it back before it aborts (value 0, trace `alloc, free`)

// The block `m` is linear: on the abort path the clause consumes it with `up.free(m)`, on the other it returns it (decision 653). A 16-byte `P` is refused, so the `with` answers 0.
//~ OUTCOME value 0
//~ TRACE alloc, free
struct P: forget { x: Int, y: Int }
handler Cap[up: Alloc] for Alloc region up {
    fallible alloc(l: Layout) {
        let big = l.size > 8usize;
        let m = up.alloc(l);
        event("alloc");
        if big { event("free"); up.free(m); abort(0) } else { m }
    }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn main[al: Alloc]() -> Int { with a = Cap[al] { let b = new[a] P { x: 1, y: 2 }; destroy b; 1 } }

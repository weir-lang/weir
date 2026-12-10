// corpus.md §5.W.2 R-alloc-abort-holds-block ❌ R-Edge: a fallible `alloc` that took a block from its backing aborts while holding it

// The block is linear, so the abort path must give it back first (A-alloc-abort-frees-block); here it would leak the backing's storage unseen (decision 653). Static only.
//~ ERROR R-Edge @10
struct P: forget { x: Int, y: Int }
handler Cap[up: Alloc] for Alloc region up {
    fallible alloc(l: Layout) {
        let big = l.size > 8usize;
        let m = up.alloc(l);
        if big { abort(0) } else { m }
    }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn main[al: Alloc]() -> Int { with a = Cap[al] { let b = new[a] P { x: 1, y: 2 }; destroy b; 1 } }

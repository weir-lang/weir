// corpus.md §5.W.2 R-alloc-layout-stored ❌ W-Type: an allocator keeps the request it was handed in its state to answer a later one with; a `Layout` is never stored

// `saved` would let `alloc` forward the previous request's layout and return its block for this one, a block of the wrong size without a forged `Layout`. A `Layout` is held whole by a parameter, local or operand, never by a field, payload or type argument (decision 653). Static only.
//~ ERROR W-Type @6
//~ ERROR W-Type @11
handler Stash[up: Alloc](mut saved: Layout) for Alloc region up {
    fallible alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct Keep: forget { l: Option<Layout> }
fn main() -> Int { 0 }

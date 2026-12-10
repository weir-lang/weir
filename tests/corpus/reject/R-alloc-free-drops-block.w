// corpus.md §5.W.2 R-alloc-free-drops-block ❌ R-Linear: a `free` clause that neither gives its block back nor `discard`s it drops a linear `Mem[_]`

// An allocator that takes nothing back says so with `discard m` (FixedBuffer's `free`); dropping the block silently is R-Linear like any linear value (decision 653). Static only.
//~ ERROR R-Linear @8
struct P: forget { x: Int }
handler NoFree[up: Alloc] for Alloc region up {
    fallible alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { () }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn main[al: Alloc]() -> Int { with a = NoFree[al] { let b = new[a] P { x: 1 }; destroy b; 1 } }

// corpus.md §5.K.208 R-no-move-of-an-allocator-in-its-own-clause ❌ R-NoMove, R-Linear: `free` hands on the allocator itself where the storage is asked, which is then left
// Found by breaking the self-hosted check: with a mutant of `of_root` (place.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Linear @8
//~ ERROR R-NoMove @8
//~ UNCHECKED outcome
handler Count[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(p: Mem[_]) { up.free(up) }
    tail resize(p: &mut Mem[_], l: Layout) {}
}
fn main[al: Alloc]() -> Int { let b = new[al] (5); destroy b; 0}

// corpus.md §5.K.207 R-bound-supply-owner-stored-by-borrow ❌ R-BoundSupply: an arena stored in a region by a borrow of the region's owner is released with it, in a `within` block that excludes what its backing does
// An owner is given values by any borrow of it. (decision 16718).
//~ ERROR R-BoundSupply @12
extern "C" fn poke(a: Int) -> Int { a }
handler Bk[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { poke(1); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) {}
}
limit soft = ground { heap, block, halt };
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] { let a = arena[bk](); let t = tracked_arena[al](); let z = &t; alloc_ref(z, a); within soft { destroy t }; 1 }
}

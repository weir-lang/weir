// corpus.md §5.K.208 R-store-swap-of-a-borrow-into-a-node ❌ R-Store: `swap` puts a borrow of `x` in a field of a node, whose `drop` reads it after `x` was written
// Found by breaking the self-hosted check: with a mutant of `origins` (lent.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Store @6
//~ UNCHECKED violation frozen-referent
struct D: destruct { r: &Int } drop { let v = *self.r; if v > 5 { event("big") } else { event("small") } }
fn main[al: Alloc]() -> Int { let x = 1; let y = 2; let r = &x; let t = tracked_arena[al](); let d = alloc_ref(t, D { r: &y }); swap(&mut d.r, &mut r); x = 9; destroy t; x }

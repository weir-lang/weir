// corpus.md §5.K.208 R-loan-node-given-a-borrow-its-arena-reads-at-the-end ❌ R-Loan: a borrow of `x` is assigned to a field of a `tracked_arena`'s node, whose `drop` reads it when the arena is destroyed
// Found by breaking the self-hosted check: with a mutant of `made` (origin.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Loan @6
//~ UNCHECKED violation frozen-referent
struct D: destruct { r: &Int } drop { let v = *self.r; if v > 5 { event("big") } else { event("small") } }
fn main[al: Alloc]() -> Int { let x = 1; let y = 2; let t = tracked_arena[al](); let d = alloc_ref(t, D { r: &y }); d.r = &x; x = 9; destroy t; x }

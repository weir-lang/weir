// corpus.md §5.K.208 A-loan-node-given-a-borrow-its-arena-never-reads ✅ R-Loan: a borrow of `x` is assigned to a field of a node of an `arena`, which runs no `drop`: `x` is written, then the arena destroyed (value 9)
// Found by breaking the self-hosted check: with a mutant of `destroys` (handing.weir) it told otherwise, and no case of a bounded pass showed it.
//~ OUTCOME value 9
struct D: forget { r: &Int }
fn main[al: Alloc]() -> Int { let x = 1; let y = 2; let t = arena[al](); let d = alloc_ref(t, D { r: &y }); d.r = &x; x = 9; destroy t; x }

// corpus.md §5.K.208 R-store-node-borrow-through-an-option-of-its-region ❌ R-Store: `use` hands `nn` a borrow of a node of region `r` beside a parameter whose type has room for an arena, not for a borrow of that region
// Found by breaking the self-hosted check: with a mutant of `lends_region` (escape.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Store @8
//~ UNCHECKED outcome
struct SOB: destruct { o: Option<Arena>,}
struct Z: forget { n: Int,}
fn nn(o: &mut SOB, i: &Int) -> Int { 0}
fn use<r: region>(o: &mut SOB, mm: Ref[r] Z) -> Int { let m = mm; nn(&mut *o, &m.n) }
fn main[al: Alloc]() -> Int {  let a = arena[al](); 0}

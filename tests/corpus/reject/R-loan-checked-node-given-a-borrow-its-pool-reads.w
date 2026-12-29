// corpus.md §5.K.208 R-loan-checked-node-given-a-borrow-its-pool-reads ❌ R-Loan: a borrow of `x` is assigned to a field of a pool's node through its checked handle, and the node's `drop` reads it when the pool is destroyed
// Found by breaking the self-hosted check: with a mutant of `stores` (lent.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Loan @6
//~ UNCHECKED violation frozen-referent
struct D: destruct { r: &Int } drop { let v = *self.r; if v > 5 { event("big") } else { event("small") } }
fn main[al: Alloc, pn: Panic]() -> Int { let x = 1; let y = 2; let t = pool[al](); let d = gen_new(t, D { r: &y }); (*[pn] d).r = &x; x = 9; destroy t; x }

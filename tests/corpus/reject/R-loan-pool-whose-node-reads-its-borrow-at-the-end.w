// corpus.md §5.K.208 R-loan-pool-whose-node-reads-its-borrow-at-the-end ❌ R-Loan: a pool's node borrows `x` and its `drop` reads that borrow, so `x` is not written before the pool ends
// Found by breaking the self-hosted check: with a mutant of `calls` (handing.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Loan @6
//~ UNCHECKED violation frozen-referent
struct D: destruct { r: &Int } drop { let v = *self.r; if v > 5 { event("big") } else { event("small") } }
fn main[al: Alloc]() -> Int { let x = 1; let t = pool[al](); let d = gen_new(t, D { r: &x }); x = 9; destroy t; x }

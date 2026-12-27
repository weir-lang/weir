// corpus.md §5.K.207 R-loan-owner-reached-by-ended-pointer ❌ R-Loan: `alloc_ref(*z, …)` reads the pointer to the arena that `z` borrows after a write of it ended that
// The operand that names the owner is a use of what it is reached through. (decision 16717).
//~ ERROR R-Loan @5
//~ UNCHECKED violation frozen-referent
fn main[al: Alloc]() -> Int { let a = arena[al](); let m = &a; let z = &m; m = m; let r = alloc_ref(*z, 5); 1 }

// corpus.md §5.P.3 A-pub-sync-two-caps ✅ A-bound-raise-no-migration's `two` and `twice` as `pub` functions with no bound written, under the root's capabilities

// a `pub` bound migrates only where it declares `migrates` (decision 140). Value 7. The `pub` shape of A-bound-raise-no-migration, with no bound written: a `pub` bound does not migrate unless it says `migrates` (decision 140), and `p` holds no linear value.
//~ OUTCOME value 7
pub fn two[t: Throw](n: Int) -> Int { if n < 0 { t.throw("neg") } else { n } }
pub fn twice[t: Throw, p: Panic](n: Int) -> Int { let x = two[t](n); if x > 100 { p.panic("big") } else { x } }
fn main[t: Throw, p: Panic]() -> Int { twice[t, p](7) }

// corpus.md §5.K.207 R-with-over-a-borrow-of-an-owner ❌ W-Name, R-Owner: `with z { … }` over a local that borrows an arena; only the local that is the owner binds its region
// Found by selfhost/fuzz (5020593, 7107692): the self-hosted check bound the owner's region there, so what the block made was let out.
//~ ERROR W-Name @6
//~ ERROR R-Owner @6
fn main[al: Alloc]() -> Unit { let s = arena[al](); keep(s) }
fn keep(s: Arena) -> Unit { let z = &s; let e = with z { new[s.alloc](1) }; destroy[s.free] e; destroy s }

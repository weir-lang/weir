// corpus.md §5.K.208 W-cont-binder-of-a-raise-clause ❌ W-Cont, R-Conform: a `raise` clause for a `once` op, with a binder it cannot have
// Found by breaking the self-hosted check: with a mutant of `within` (install.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Conform @7
//~ ERROR W-Cont @7
//~ UNCHECKED outcome
effect P { once op a() -> Unit;}
handler Full[f: Fatal, al: Alloc] for P { raise a() cont k { let r = resume k(()); f.fatal("done") } }
fn main[f: Fatal, al: Alloc]() -> Unit { let d = with h = Full[f, al] {};}

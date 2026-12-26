// corpus.md §5.K.208 R-unused-alloc-of-a-clause-that-resumes-last ❌ R-UnusedCap: `resume k(())` is the clause's tail, which keeps no frame (R-FrameAlloc), so `al` has no use
// Found by breaking the self-hosted check: with a mutant of `Uses::driven` (unused.weir) it told otherwise, and no other case showed it.
//~ ERROR R-UnusedCap @6
//~ UNCHECKED outcome
effect Park { once op wait() -> Unit; }
handler H[al: Alloc] for Park shared { once wait() cont k { resume k(()) } }
fn main() -> Unit {}

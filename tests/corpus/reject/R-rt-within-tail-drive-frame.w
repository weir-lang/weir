// corpus.md §5.E R-rt-within-tail-drive-frame ❌ R-Residual: a `within` block in a clause ends in a tail `resume`, which gives the clause's frame chunk back
// `a` resumes outside its tail position, so each run of a clause its drive loop makes takes a frame chunk from `al` (R-FrameAlloc clause 6); `b`'s run is one, and its tail `resume`, the `within` block's value, gives the chunk back (clause 7): a `free` on `al` charged where the drive runs, inside the block, `Free`, which `names only {}` excludes (decision 6302).
// The chunk goes back once the clause's blocks, the `within` among them, have ended (core.md §4, decision 11320), as native code's clause returns to its loop first: the rejection is conservative, and no monitor fires.
//~ ERROR R-Residual @8
effect P { once op a() -> Unit; once op b() -> Unit; }
handler H[al: Alloc] for P {
    once a() cont k { let r = resume k(()); r }
    once b() cont k { within names only {} edges {} { resume k(()) } }
}
fn main[al: Alloc]() -> Int { with h = H[al] { h.a(); h.b(); 1 } }

// corpus.md §5.M.1 R-resume-not-cont ❌ W-Type

// `resume` takes a continuation.
//~ ERROR W-Type @7
//~ UNCHECKED ill-formed
effect Park { once op park() -> Unit; }
handler PH[al: Alloc] for Park { once park() cont k { let x = 1; resume x(()); resume k(()) } }
fn main[al: Alloc]() -> Unit { with p = PH[al] { p.park() } }

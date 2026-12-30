// corpus.md §5.J R-pause-strict-handler-wait-across-an-rc ❌ R-Migrate: a call that pauses through a `strict` handler's capability moves the caller's frames: an `Rc` may not be live across it
//~ ERROR R-Migrate @7
//~ UNCHECKED violation migration
effect Y { tail op read() -> Int; linear op rest() -> Unit; }
handler H for Y shared strict { tail read() { 1 } linear rest() cont k { migrate(); resume k(()) } }
fn g[y: Y]() -> Int { y.rest(); y.read() }
fn main[al: Alloc, fr: Free]() -> Int { with y = H { let c = rc[al](2); let n = g[y](); let v = *c; destroy c; v +% n } }

// corpus.md §5.J A-pause-strict-handler-read-across-an-rc ✅ a call given a `strict` handler's capability that performs only its `tail` op is no migration point: an `Rc` is live across it
//~ OUTCOME value 3
effect Y { tail op read() -> Int; linear op rest() -> Unit; }
handler H for Y shared strict { tail read() { 1 } linear rest() cont k { migrate(); resume k(()) } }
fn g[y: Y]() -> Int { y.read() }
fn main[al: Alloc, fr: Free]() -> Int { with y = H { let c = rc[al](2); let n = g[y](); let v = *c; destroy c; v +% n } }

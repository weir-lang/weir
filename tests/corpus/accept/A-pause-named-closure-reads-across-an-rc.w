// corpus.md §5.J A-pause-named-closure-reads-across-an-rc ✅ a closure called by name that only reads the `strict` handler it is given moves no thread: an `Rc` is live across the call
//~ OUTCOME value 6
effect Y { tail op read() -> Int; linear op rest() -> Unit; }
handler Move for Y shared strict { tail read() { 1 } linear rest() cont k { migrate(); resume k(()) } }
fn main[al: Alloc, fr: Free]() -> Int {
    with out = Move { let r = rc[al](5); let g = fn[y: Y] || -> Int { y.read() }; let n = g[out](); let q = *r; destroy r; n +% q }
}

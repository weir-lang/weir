// corpus.md §5.J A-pause-clause-reads-after-its-resume ✅ a clause that only reads the `strict` handler it is given, after its `resume`, moves no thread: an `Rc` lives across the `with`
//~ OUTCOME value 6
effect Y { tail op read() -> Int; linear op rest() -> Unit; }
handler H for Y shared strict { tail read() { 1 } linear rest() cont k { migrate(); resume k(()) } }
effect E { once op go() -> Int; }
handler K[y: Y, al: Alloc] for E shared { once go() cont k { let r = resume k(1); let n = y.read(); r } }
fn main[al: Alloc, fr: Free]() -> Int {
    with y = H { let r = rc[al](5); let v = with e = K[y, al] { e.go() }; let q = *r; destroy r; q +% v }
}

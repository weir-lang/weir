// corpus.md §5.J R-pause-recursion-waits-without-alloc ❌ R-FrameAlloc: a recursive function that pauses takes no `Alloc`: its frames nest without bound (R-FrameAlloc clause 5)
// The twin A-pause-mutual-recursion-reads pauses through nothing and needs none.
//~ ERROR R-FrameAlloc @11
//~ UNCHECKED outcome
effect Y { tail op read() -> Int; once op wait() -> Unit; linear op rest() -> Unit; }
handler H for Y {
    tail read() { 1 }
    once wait() cont k { resume k(()) }
    linear rest() cont k { resume k(()) }
}
fn g[y: Y](n: Int) -> Int { if n < 1 { y.rest(); 0 } else { g[y](n -% 1) } }
fn f[y: Y]() -> Int { g[y](2) }
fn main() -> Int { with y = H { f[y]() } }

// corpus.md §5.J A-pause-mutual-recursion-reads ✅ two functions that call each other pause through nothing: the least fixpoint of `pauses`, and no frame of either is a chunk of an `Alloc`
// A call on a cycle takes no S edge where no function of the cycle pauses (R-FrameAlloc clause 5).
//~ OUTCOME value 1
effect Y { tail op read() -> Int; once op wait() -> Unit; linear op rest() -> Unit; }
handler H for Y {
    tail read() { 1 }
    once wait() cont k { resume k(()) }
    linear rest() cont k { resume k(()) }
}
fn even[y: Y](n: Int) -> Int { if n < 1 { y.read() } else { odd[y](n -% 1) } }
fn odd[y: Y](n: Int) -> Int { if n < 1 { 0 } else { even[y](n -% 1) } }
fn f[y: Y]() -> Int within edges {A} { even[y](4) }
fn main() -> Int { with y = H { f[y]() } }

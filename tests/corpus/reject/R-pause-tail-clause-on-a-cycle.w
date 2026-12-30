// corpus.md §5.J R-pause-tail-clause-on-a-cycle ❌ R-Conform, R-FrameAlloc: a `tail` clause calls the function that installs its handler, which pauses: the rounds settle, and the clause lets an S edge out
// The round that learns the pause adds its scheduling cause and takes back none (decision 17011): the checker had ended in an internal error, found by generated programs.
//~ ERROR R-Conform @9
//~ ERROR R-FrameAlloc @9
//~ UNCHECKED outcome
effect Y { tail op read() -> Int; linear op rest() -> Unit; }
effect Q { tail op q() -> Int; }
handler H for Y { tail read() { 1 } linear rest() cont k { resume k(()) } }
handler K[y: Y] for Q shared { tail q() { f[y](0) } }
fn f[y: Y](n: Int) -> Int { if n < 1 { y.rest(); 0 } else { with q = K[y] { q.q() } } }
fn main() -> Int { with y = H { f[y](3) } }

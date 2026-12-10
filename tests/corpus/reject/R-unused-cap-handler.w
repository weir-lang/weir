// corpus.md §5.W.29 R-unused-cap-handler ❌ R-UnusedCap: a handler's capability parameter no clause or `finally` uses is rejected: every `with` installing it must supply it
// `Fixed`'s clause answers a constant, and its clause resumes in tail position, so R-FrameAlloc needs no `Alloc` either.
//~ ERROR R-UnusedCap @5
effect Get { tail op get() -> Int; }
handler Fixed[al: Alloc] for Get { tail get() { 7 } }
fn main[al: Alloc]() -> Int { with g = Fixed[al] { g.get() } }
//| effect Get {
//|     fn get() -> Int;
//| }
//| handler Fixed for Get with Alloc {
//|     fn get() {
//|         7
//|     }
//| }
//| fn main() -> Int with Alloc {
//|     with Fixed { get() }
//| }

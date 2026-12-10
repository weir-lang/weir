// corpus.md §5.K.26 R-framealloc-held-other-op ❌ R-FrameAlloc, R-NoReentry: a closure passed to `run`, which takes no held parameter, still nests `step`'s frame in its own when `spawn` holds its parameter, so the cycle through `run` is refused; the closure re-enters `run`'s capability, so R-NoReentry refuses it too
//~ ERROR R-FrameAlloc @5
//~ ERROR R-NoReentry @5
effect Ex2 { once op run(g: fn() -> Unit) -> Unit; tail op spawn(f: held fn() -> Unit) -> Unit; }
fn step[r: Ex2](i: Int) -> Unit { if i > 0 { r.run(|| -> Unit { step[r](i -% 1) }) } else { () } }
fn main() -> Int { 0 }

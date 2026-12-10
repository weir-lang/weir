// corpus.md §5.K.26 A-framealloc-held-closure-cap-cycle ✅ A-framealloc-held-closure-cap's neighbour on a cycle: a closure performs the held op on its own capability parameter, so the literal it hands, whose call of `step` may suspend, is no frame edge and `step` takes no `Alloc` (value 7)
// Decision 10327: the held op's capability resolves to the closure's parameter; read as unresolved, the literal's call would put `step` on a frame cycle (R-FrameAlloc).
//~ OUTCOME value 7
effect Ex2 { once op run(g: fn[e: Ex2]() -> Unit) -> Unit; tail op spawn(f: held fn[e: Ex2]() -> Unit) -> Unit; }
handler Sink for Ex2 { once run(g: fn[e: Ex2]() -> Unit) cont k { resume k(()) } tail spawn(f: fn[e: Ex2]() -> Unit) { () } }
fn step[r: Ex2](i: Int) -> Unit { if i > 0 { r.run(fn[e: Ex2] || -> Unit { e.spawn(fn[e2: Ex2] || -> Unit { step[e2](i -% 1) }) }) } else { () } }
fn main() -> Int { with ex = Sink() { step[ex](2) }; 7 }

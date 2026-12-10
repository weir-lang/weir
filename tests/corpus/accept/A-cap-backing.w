// corpus.md §5.A A-cap-backing ✅ refill delegates to a strictly outer capability (R-With, R-Conform: the outer `alloc` is `fallible` and so is the clause's declared kind)

// Refill delegates to `up`, which is strictly outer (R-With); the clause conforms (R-Conform).
//~ OUTCOME value 5
handler ArenaOver[up: Alloc] for Alloc region up { fallible alloc(l: Layout) { up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
struct V: forget { x: Int }
fn work[a: Alloc](n: Int) -> Int { let v = new[a] V { x: n }; let r = v.x; forget v; r }
fn main[alloc: Alloc]() -> Int { with a = ArenaOver[alloc] { work[a](5) } }
//| fn g() with Alloc { with a = arena_over(alloc) { work() } }

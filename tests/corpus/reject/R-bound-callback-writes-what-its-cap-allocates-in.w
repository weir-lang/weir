// corpus.md §5.K.208 R-bound-callback-writes-what-its-cap-allocates-in ❌ R-Bound, R-Home: the closure is given the capability of an arena made inside `b1`, and reads a cell of the arena `a` through a handle on both sides of a call that allocates
// Found by breaking the self-hosted check: without what `holds_handle` (crossing.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ ERROR R-Home @10
//~ ERROR R-Bound @13
//~ UNCHECKED violation region-identity
struct K: forget copy { v: Int }
fn need(x: Int) -> Int requires x < 10 { x }
fn run(f: fn() -> Unit) -> Unit {}
handler Wa<r: region>[up: Alloc](y: Ref[r] K) for Alloc region up shared { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) {} }
fn b2[b: Alloc](f: fn[c: Alloc]() -> Int) -> Int { let e = arena[b](); with e { f[e.alloc]() } }
fn b1<r: region>[al: Alloc](y: Ref[r] K, f: fn[c: Alloc]() -> Int) -> Int { with b = Wa[al](y) { b2[b](f) } }
fn use[c: Alloc]() -> Unit { let x = arena[c](); let z = alloc_ref(x, 1);}
fn main[al: Alloc]() -> Int { let a = arena[al](); let y = alloc_ref(a, K { v: 3 }); b1[al](y, fn[c: Alloc] || -> Int { let p = &*y; if p.v < 10 { run(|| -> Unit { use[c]() }); need(p.v) } else { 0 } }) }

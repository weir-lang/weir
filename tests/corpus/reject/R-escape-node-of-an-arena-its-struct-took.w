// corpus.md §5.K.208 R-escape-node-of-an-arena-its-struct-took ❌ R-Escape: `f` takes `w` whole, with the arena it owns, and returns the borrow a node of it holds, which was set to another node of that arena
// Found by breaking the self-hosted check: with a mutant of `step` (nodes.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Escape @8
//~ UNCHECKED violation region-liveness
struct P: forget copy { x: Int, q: &Int }
struct WA: forget { r: Ref[home] P, a: Arena }
fn f<r: region>(w: WA) -> &Int { (*w.r).q }
fn main[al: Alloc]() -> Int { let z = 7; let a = arena[al](); let s = alloc_ref(a, P { x: 5, q: &z }); let r = alloc_ref(a, P { x: 2, q: &z }); (*r).q = &(*s).x; let w = WA { r: r, a: a }; let k = f(w); *k }

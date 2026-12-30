// corpus.md §5.K.208 R-entryfact-cleanup-frees-through-a-writer ❌ R-EntryFact: the inner cleanup frees `o` through `Wr`, whose `free` writes `y.v`, before the outer one relies on what was known of `p.v`
// Found by breaking the self-hosted check: without what `hides` (prove.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ ERROR R-EntryFact @10
//~ UNCHECKED violation fact
fn need(x: Int) -> Int requires x < 10 { x }
struct K: forget copy { v: Int }
handler Wr<r: region>[up: Alloc](y: Ref[r] K) for Alloc region up shared { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { let y = self.y; y.v = 99; up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
handler Ct for Throw { raise throw(m: Str) { 0 } }
fn may[t: Throw](k: Int) -> Int { if k < 3 { t.throw("no") } else { k } }
fn main[al: Alloc]() -> Int { let a = arena[al](); let y = alloc_ref(a, K { v: 3 }); let p = &*y; with t = Ct { with b = Wr[al](y) { if p.v < 10 { { let o = new[b] (1); let v = may[t](1) on_abort { destroy o }; destroy o; v } on_abort { let z = need(p.v); } } else { 0 } } } }

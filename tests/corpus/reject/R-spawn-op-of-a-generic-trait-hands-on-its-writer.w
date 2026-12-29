// corpus.md §5.K.208 R-spawn-op-of-a-generic-trait-hands-on-its-writer ❌ R-Spawn: a value made by one op is passed to another by a function generic in it: it owns an arena whose `free` writes the node that the second handler's state reads
// Found by breaking the self-hosted check: with a mutant of `offers` (unnamed.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Spawn @22
//~ UNCHECKED violation noalias
struct K: forget copy { v: Int }
handler Wr<r: region>[up: Alloc](y: Ref[r] K) for Alloc region up shared {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { let y = self.y; y.v = 99; up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn need(x: Int) -> Int requires x < 10 { x }
fn mk[b: Alloc]() -> Option<Arena> { let a = arena[b](); let r = alloc_ref(a, 1); Some<Arena>(a) }
fn empty(h: &mut Option<Arena>) -> Unit { *h = None<Arena>() }
effect Go { tail op go() -> Unit; }
effect Ev<T> { tail op ev(h: T) -> Int; }
handler HV<T: destruct, r: region>(y: Ref[r] K) for Ev<T> shared { tail ev(h: T) { let y = self.y; kk<T>(h, &*y) } }
fn kk<T: destruct>(h: T, m: &K) -> Int { let n = m.v; destroy h; n +% m.v }
effect Gv<T> { tail op gv() -> T; }
handler MkO[b: Alloc] for Gv<Option<Arena>> shared { tail gv() { mk[b]() } }
fn mid<T: destruct>[m: Gv<T>, v: Ev<T>]() -> Int { v.ev(m.gv()) }
fn main[al: Alloc]() -> Int { let a = arena[al](); let y = alloc_ref(a, K { v: 3 });
  with b = Wr[al](y) { with m = MkO[b] { with v = HV<Option<Arena>>(y) { mid<Option<Arena>>[m, v]() } } } }

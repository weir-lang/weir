// corpus.md §5.S.1 R-spawn-callback-given-writer ❌ R-Spawn: a function gives the callback it is handed a capability whose clause writes the region its other parameter names, and the closure relies on a fact it read there
//~ ERROR R-Spawn @21
//~ ERROR R-Spawn @24
// A callback that takes a capability runs its holder's clauses inside it, so what its captures reach counts (clause 26, decision 16637). The second hands it one over an owner. A-owner-handed-apart has a callback given none.
struct K: forget copy { v: Int }
handler Wr<r: region>[up: Alloc](y: Ref[r] K) for Alloc region up shared {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { let y = self.y; y.v = 99; up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Go { tail op go() -> Unit; }
handler Set<r: region>(y: Ref[r] K) for Go { tail go() { let y = self.y; y.v = 99 } }
handler Empties(mut o: &mut Option<Arena>) for Go { tail go() { *self.o = None<Arena>() } }
fn need(x: Int) -> Int requires x < 10 { x }
fn mk[b: Alloc]() -> Option<Arena> { let a = arena[b](); let r = alloc_ref(a, 1); Some<Arena>(a) }
fn gives<r: region>(y: Ref[r] K, f: fn[g: Go]() -> Int) -> Int { with g = Set(y) { f[g]() } }
fn lends(o: &mut Option<Arena>, f: fn[g: Go]() -> Int) -> Int { with g = Empties(&mut *o) { f[g]() } }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, K { v: 3 });
    let n = gives(y, fn[g: Go] || -> Int { let p = &*y; if p.v < 10 { g.go(); need(p.v) } else { 0 } });
    y.v = 3;
    with b = Wr[al](y) { let o = mk[b]();
        n +% lends(&mut o, fn[g: Go] || -> Int { let p = &*y; if p.v < 10 { g.go(); need(p.v) } else { 0 } }) }
}

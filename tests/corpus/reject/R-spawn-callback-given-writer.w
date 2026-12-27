// corpus.md §5.S.1 R-spawn-callback-given-writer ❌ R-Spawn: a function gives the callback it is handed a capability whose clause writes the region its other parameter names, and the closure relies on a fact it read there
//~ ERROR R-Spawn @26
//~ ERROR R-Spawn @28
//~ ERROR R-Spawn @30
//~ ERROR R-Spawn @33
// A callback given a capability its holder makes runs that one's clauses inside it, so what its captures reach counts for what they write (clause 26, decisions 16637, 16638). The second hands it one over an owner; the third passes it on; the fourth calls it in a closure of its own. A-callback-given-apart has callbacks given others.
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
fn on<r: region>(y: Ref[r] K, f: fn[g: Go]() -> Int) -> Int { gives(y, f) }
fn call(h: fn() -> Int) -> Int { h() }
fn wraps<r: region>(y: Ref[r] K, f: fn[g: Go]() -> Int) -> Int { with g = Set(y) { call(|| -> Int { f[g]() }) } }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, K { v: 3 });
    let n = gives(y, fn[g: Go] || -> Int { let p = &*y; if p.v < 10 { g.go(); need(p.v) } else { 0 } });
    y.v = 3;
    n = n +% on(y, fn[g: Go] || -> Int { let p = &*y; if p.v < 10 { g.go(); need(p.v) } else { 0 } });
    y.v = 3;
    n = n +% wraps(y, fn[g: Go] || -> Int { let p = &*y; if p.v < 10 { g.go(); need(p.v) } else { 0 } });
    y.v = 3;
    with b = Wr[al](y) { let o = mk[b]();
        n +% lends(&mut o, fn[g: Go] || -> Int { let p = &*y; if p.v < 10 { g.go(); need(p.v) } else { 0 } }) }
}

// corpus.md §5.K.4 R-owner-handed-writes-fact ❌ R-Spawn: a function is handed a slot holding an arena and a handle to what that arena's allocator writes when it is released, hands on a closure whose call empties the slot, and relies on a fact it read before
//~ ERROR R-Spawn @28
//~ ERROR R-Spawn @32
//~ ERROR R-Spawn @36
//~ ERROR R-Spawn @40
// Nothing in the function sees what the backing writes: neither the closure's summary nor the callee's says it. The hand-over is where both are known (R-Owner clause 14, R-Spawn clause 26, decision 16635). The capability that empties the slot is one such value, a struct holding the owner and the handle another, and a handler whose state holds the handle, performed on with the slot, a third. A-owner-handed-apart has the neighbours.
//~ UNCHECKED violation fact
struct K: forget copy { v: Int }
handler Wr<r: region>[up: Alloc](y: Ref[r] K) for Alloc region up shared {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { let y = self.y; y.v = 99; up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct Both<T: forget>: forget { o: Option<Arena>, y: T }
effect Em { tail op em(h: &mut Option<Arena>) -> Int; }
handler Reads<r: region>(y: Ref[r] K) for Em { tail em(h: &mut Option<Arena>) { let y = self.y; let p = &*y; if p.v < 10 { run(|| -> Unit { empty(&mut *h) }); need(p.v) } else { 0 } } }
effect Go { tail op go() -> Unit; }
handler Empties(mut o: &mut Option<Arena>) for Go { tail go() { *self.o = None<Arena>() } }
fn need(x: Int) -> Int requires x < 10 { x }
fn mk[b: Alloc]() -> Option<Arena> { let a = arena[b](); let r = alloc_ref(a, 1); Some<Arena>(a) }
fn empty(h: &mut Option<Arena>) -> Unit { *h = None<Arena>() }
fn run(f: fn() -> Unit) -> Unit { f() }
fn slot<r: region>(o: &mut Option<Arena>, y: Ref[r] K) -> Int { let p = &*y; if p.v < 10 { run(|| -> Unit { empty(&mut *o) }); need(p.v) } else { 0 } }
fn both<r: region>(b: Both<Ref[r] K>) -> Int { let y = b.y; let p = &*y; if p.v < 10 { run(|| -> Unit { empty(&mut b.o) }); need(p.v) } else { 0 } }
fn cap<r: region>[g: Go](y: Ref[r] K) -> Int { let p = &*y; if p.v < 10 { g.go(); need(p.v) } else { 0 } }
fn one<r: region>[al: Alloc](y: Ref[r] K) -> Int {
    with b = Wr[al](y) { let o = mk[b]();
        slot(&mut o, y) }
}
fn two<r: region>[al: Alloc](y: Ref[r] K) -> Int {
    with b = Wr[al](y) { let o = mk[b](); with g = Empties(&mut o) {
        cap[g](y) } }
}
fn three<r: region>[al: Alloc](y: Ref[r] K) -> Int {
    with b = Wr[al](y) {
        both(Both<Ref[r] K> { o: mk[b](), y: y }) }
}
fn four<r: region>[al: Alloc](y: Ref[r] K) -> Int {
    with b = Wr[al](y) { let o = mk[b](); with g = Reads(y) {
        g.em(&mut o) } }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, K { v: 3 });
    one[al](y) +% two[al](y) +% three[al](y) +% four[al](y)
}

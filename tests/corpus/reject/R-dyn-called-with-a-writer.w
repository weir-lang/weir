// corpus.md §5.S.1 R-dyn-called-with-a-writer ❌ R-Spawn: a boxed closure that captured a borrow of a node is called with a capability whose clause writes the node, itself, through a borrow of the box, and with an allocator that writes it on a release
//~ ERROR R-Spawn @24
//~ ERROR R-Spawn @27
//~ ERROR R-Spawn @30
// The box's body sees neither where its capture points nor what the clause writes: the call hands it both (R-Spawn clause 27, decision 16643). A-cap-apart-by-type calls one beside a writer of another type.
//~ UNCHECKED violation fact
struct K: forget copy { v: Int }
effect Go { tail op go() -> Unit; }
handler Set<r: region>(y: Ref[r] K) for Go shared { tail go() { let y = self.y; y.v = 99 } }
handler Wr<r: region>[up: Alloc](y: Ref[r] K) for Alloc region up shared {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { let y = self.y; y.v = 99; up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn need(x: Int) -> Int requires x < 10 { x }
fn run(f: fn() -> Unit) -> Unit { f() }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, K { v: 3 });
    let m = &*y;
    let d = dyn[al] & fn[g: Go] || -> Int { if m.v < 10 { g.go(); need(m.v) } else { 0 } };
    let e = dyn[al] & fn[c: Alloc] || -> Int { if m.v < 10 { run(|| -> Unit { let x = new[c](1); destroy[c] x }); need(m.v) } else { 0 } };
    let n = with w = Set(y) {
        d[w]() };
    y.v = 3;
    n = n +% with w = Set(y) { let b = &d;
        b[w]() };
    y.v = 3;
    n = n +% with k = Wr[al](y) {
        e[k]() };
    destroy[al] e;
    destroy[al] d;
    n
}

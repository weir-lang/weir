// corpus.md §5.S.1 R-cap-handed-beside-writer ❌ R-Spawn: a capability whose clause runs a callback, or empties a slot it is handed, holds a node in its state and relies on a fact it read there, and what the run writes is that node: a closure at the perform or at a call, another capability at a call or a `with`, an owner made over one, the function that is handed both
//~ ERROR R-Spawn @33
//~ ERROR R-Spawn @41
//~ ERROR R-Spawn @44
//~ ERROR R-Spawn @47
//~ ERROR R-Spawn @50
//~ ERROR R-Spawn @53
// The clause calls code whose writes it cannot see, and the function handed both sees neither state (R-Spawn clause 27, decision 16640). A-cap-handed-apart has the neighbours.
//~ UNCHECKED violation fact
struct K: forget copy { v: Int }
handler Wr<r: region>[up: Alloc](y: Ref[r] K) for Alloc region up shared {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { let y = self.y; y.v = 99; up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Go { tail op go() -> Unit; }
effect Visit { tail op visit(f: fn() -> Unit) -> Int; }
effect Em { tail op em(h: &mut Option<Arena>) -> Int; }
effect Two { tail op two() -> Int; }
handler Set<r: region>(y: Ref[r] K) for Go { tail go() { let y = self.y; y.v = 99 } }
handler Holds<r: region>(y: Ref[r] K) for Visit { tail visit(f: fn() -> Unit) { let y = self.y; let p = &*y; if p.v < 10 { f(); need(p.v) } else { 0 } } }
handler Reads<r: region>(y: Ref[r] K) for Em { tail em(h: &mut Option<Arena>) { let y = self.y; let p = &*y; if p.v < 10 { run(|| -> Unit { empty(&mut *h) }); need(p.v) } else { 0 } } }
handler Both[g: Visit, w: Go] for Two { tail two() { g.visit(|| -> Unit { w.go() }) } }
fn need(x: Int) -> Int requires x < 10 { x }
fn empty(h: &mut Option<Arena>) -> Unit { *h = None<Arena>() }
fn run(f: fn() -> Unit) -> Unit { f() }
fn passes[g: Visit](f: fn() -> Unit) -> Int { g.visit(f) }
fn joins[g: Visit, w: Go]() -> Int { g.visit(|| -> Unit { w.go() }) }
fn writes<r: region>[g: Visit](y: Ref[r] K) -> Int { g.visit(|| -> Unit { y.v = 99 }) }
fn makes[b: Alloc, g: Em]() -> Int { let a = arena[b](); let r = alloc_ref(a, 1); let o = Some<Arena>(a); g.em(&mut o) }
fn here<r: region>(y: Ref[r] K) -> Int {
    with g = Holds(y) {
        g.visit(|| -> Unit { y.v = 99 }) }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, K { v: 3 });
    let n = here(y);
    y.v = 3;
    n = n +% with g = Holds(y) {
        passes[g](|| -> Unit { y.v = 99 }) };
    y.v = 3;
    n = n +% with g = Holds(y) { with w = Set(y) {
        joins[g, w]() } };
    y.v = 3;
    n = n +% with g = Holds(y) {
        writes[g](y) };
    y.v = 3;
    n = n +% with g = Holds(y) { with w = Set(y) {
        with t = Both[g, w] { t.two() } } };
    y.v = 3;
    n +% with b = Wr[al](y) { with g = Reads(y) {
        makes[b, g]() } }
}

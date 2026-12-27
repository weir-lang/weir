// corpus.md §5.S.1 A-cap-handed-apart ✅ R-Spawn: R-cap-handed-beside-writer's neighbours: beside a closure or a capability that writes a node, a capability whose clauses run no code they are handed and holds that node, one that runs a callback and holds a node of another region, and one that runs a callback that only reads; an allocator whose clauses log through a capability handed beside the arena
// What an instance's clauses keep of its state, no other code runs over unless they are handed that code (R-Spawn clause 27, decision 16640).
struct K: forget copy { v: Int }
effect Log { tail op log(n: Int) -> Unit; }
effect Visit { tail op visit(f: fn() -> Unit) -> Int; }
handler Sum<r: region>(y: Ref[r] K) for Log shared { tail log(n: Int) { let y = self.y; y.v = y.v +% n } }
handler Peeks<r: region>(y: Ref[r] K, mut n: Int) for Log { tail log(n: Int) { let y = self.y; self.n = self.n +% y.v } }
handler Holds<r: region>(y: Ref[r] K) for Visit { tail visit(f: fn() -> Unit) { let y = self.y; let p = &*y; if p.v < 10 { f(); need(p.v) } else { 0 } } }
handler Logs[up: Alloc, l: Log] for Alloc region up shared {
    tail alloc(s: Layout) { l.log(1); up.alloc(s) }
    tail free(m: Mem[_]) { l.log(2); up.free(m) }
    tail resize(m: &mut Mem[_], s: Layout) { up.resize(m, s) }
}
fn need(x: Int) -> Int requires x < 10 { x }
fn twice[l: Log](f: fn() -> Unit) -> Unit { l.log(1); f(); l.log(1) }
fn joins[g: Visit, l: Log]() -> Int { g.visit(|| -> Unit { l.log(1) }) }
fn writes<r: region>[g: Visit](y: Ref[r] K) -> Int { g.visit(|| -> Unit { y.v = 5 }) }
fn makes[l: Log](e: &Arena) -> Int { l.log(3); let z = alloc_ref(e, 1); l.log(4); *z }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, K { v: 3 });
    let c = arena[al]();
    let k = alloc_ref(c, K { v: 4 });
    with l = Peeks(y, 0) { twice[l](|| -> Unit { y.v = y.v +% 1 }) };
    with l = Sum(y) {
        let n = with g = Holds(k) { joins[g, l]() +% writes[g](y) +% g.visit(|| -> Unit { y.v = 6 }) };
        n = n +% with g = Holds(y) { let z = 0; g.visit(|| -> Unit { z = y.v }) };
        with b = Logs[al, l] { let e = arena[b](); n +% makes[l](&e) }
    }
}

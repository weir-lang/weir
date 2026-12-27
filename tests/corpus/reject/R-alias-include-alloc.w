// corpus.md §5.J R-alias-include-alloc ❌ W-Cap: a program effect `Al2` including `Alloc` takes a user handler, whose capability backs an arena
// Only a handler of `Alloc` itself backs an owner (W-Cap clause 7, decision 16639), so what a release writes is asked of one effect. R-alias-include-lock is the same rule for a root-only effect.
//~ ERROR W-Cap @6
effect Al2 : Alloc { tail op peek() -> Int; }
struct K: forget copy { v: Int }
handler W2<r: region>[up: Alloc](y: Ref[r] K) for Al2 region up shared {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { let y = self.y; y.v = 99; up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
    tail peek() { self.y.v }
}
fn mk[b: Alloc]() -> Option<Arena> { let a = arena[b](); let r = alloc_ref(a, 1); Some<Arena>(a) }
fn need(x: Int) -> Int requires x < 10 { x }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, K { v: 3 });
    with b = W2[al](y) { let o = mk[b](); let p = &*y; if p.v < 10 { o = None<Arena>(); need(p.v) } else { 0 } }
}

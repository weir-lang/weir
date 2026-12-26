// corpus.md §5.K.4 A-owner-release-in-callee-writes-fact ✅ R-EntryFact: R-owner-release-in-callee-writes-fact's neighbours: the fact is read again after the call, or the backing writes nothing it rests on (decision 16578)
//~ OUTCOME value 7
struct K: forget copy { v: Int }
handler Wr<r: region>[up: Alloc](y: Ref[r] K) for Alloc region up shared {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { let y = self.y; y.v = 2; up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
handler Count[up: Alloc](mut n: Int) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { self.n = self.n +% 1; up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn need(x: Int) -> Int requires x < 10 { x }
fn mk[b: Alloc]() -> Option<Arena> { let a = arena[b](); let r = alloc_ref(a, K { v: 1 }); Some<Arena>(a) }
fn empty(h: &mut Option<Arena>) -> Unit { *h = None<Arena>() }
fn quiet<r: region>[al: Alloc](y: Ref[r] K) -> Int {
    with b = Count[al](0) { let p = &*y; let o = mk[b](); if p.v < 10 { empty(&mut o); need(p.v) } else { 0 } }
}
fn again<r: region>[al: Alloc](y: Ref[r] K) -> Int {
    with b = Wr[al](y) { let p = &*y; let o = mk[b]();
        if p.v < 10 { empty(&mut o); if p.v < 10 { need(p.v) } else { 0 } } else { 0 } }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, K { v: 5 });
    let n = quiet[al](y);
    y.v = 2;
    n +% again[al](y)
}

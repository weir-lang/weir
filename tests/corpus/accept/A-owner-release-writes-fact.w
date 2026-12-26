// corpus.md §5.K.4 A-owner-release-writes-fact ✅ R-EntryFact, R-Loan: R-owner-release-writes-fact's neighbours: the fact is read again after the release, or the released owner's backing writes nothing a fact rests on (decisions 16576, 16577)
//~ OUTCOME value 9
// --- shared setup ---
struct K: forget copy { v: Int }
effect Ex { raise op ex() -> !; }
handler Catch for Ex { raise ex() { 3 } }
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
fn mk[b: Alloc]() -> Arena { let a = arena[b](); let r = alloc_ref(a, K { v: 1 }); a }
fn again<r: region>[al: Alloc](y: Ref[r] K) -> Int {
    with b = Wr[al](y) { let p = &*y; let a = mk[b]();
        if p.v < 10 { { let h = a; () }; if p.v < 10 { need(p.v) } else { 0 } } else { 0 } }
}
fn quiet<r: region>[al: Alloc](y: Ref[r] K) -> Int {
    with b = Count[al](0) { let p = &*y; let a = mk[b]();
        if p.v < 10 { { let h = a; () }; need(p.v) } else { 0 } }
}
fn arm<r: region>[al: Alloc, c: Ex](y: Ref[r] K) -> Int {
    with b = Count[al](0) { let p = &*y; let a = mk[b](); let acc = 0;
        if p.v < 10 { let k = { let h = a; if coin() { c.ex() } else { () }; h } on_abort { acc = need(p.v); () }; 3 } else { 0 } }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, K { v: 3 });
    let n = again[al](y) +% quiet[al](y);
    let m = with c = Catch { arm[al, c](y) };
    n +% m +% 2
}

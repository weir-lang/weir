// corpus.md §5.K.4 R-owner-release-writes-fact ❌ R-EntryFact, R-Loan: an owner released where its scope or an abort ends it runs its backing's `free` clause, which writes what a fact read through a borrow rests on
// Nothing a silent release's backing wrote was written where it ran (decision 16577), and an abort's release was charged after the guard it runs before (decision 16576): at a block's end, in a `match` payload, over an overwritten owner, and into an `on_abort` arm by a fact and by a lent borrow. A-owner-release-writes-fact has the neighbours.
//~ ERROR R-EntryFact @28
//~ ERROR R-EntryFact @32
//~ ERROR R-EntryFact @36
//~ ERROR R-EntryFact @40
//~ ERROR R-Loan @44
//~ UNCHECKED violation fact
struct K: forget copy { v: Int }
effect Ex { raise op ex() -> !; }
handler Catch for Ex { raise ex() { 7 } }
handler Wr<r: region>[up: Alloc](y: Ref[r] K) for Alloc region up shared {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { let y = self.y; y.v = 99; up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Vw { tail op vw() -> &Int; tail op st() -> Unit; }
handler Look(n: Int, mut k: Int) for Vw { tail vw() { &self.n } tail st() { self.k = 99 } }
handler St[up: Alloc, v: Vw](n: Int) for Alloc region up shared {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { v.st(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn need(x: Int) -> Int requires x < 10 { x }
fn mk[b: Alloc]() -> Arena { let a = arena[b](); let r = alloc_ref(a, K { v: 1 }); a }
fn block<r: region>[al: Alloc](y: Ref[r] K) -> Int {
    with b = Wr[al](y) { let p = &*y; let a = mk[b]();
        if p.v < 10 { { let h = a; () }; need(p.v) } else { 0 } }
}
fn payload<r: region>[al: Alloc](y: Ref[r] K) -> Int {
    with b = Wr[al](y) { let p = &*y; let o = Some<Arena>(mk[b]());
        if p.v < 10 { match o { Some(h) => { () }, None => { () } }; need(p.v) } else { 0 } }
}
fn over<r: region>[al: Alloc](y: Ref[r] K) -> Int {
    with b = Wr[al](y) { let p = &*y; let o = Some<Arena>(mk[b]());
        if p.v < 10 { o = None<Arena>; need(p.v) } else { 0 } }
}
fn arm<r: region>[al: Alloc, c: Ex](y: Ref[r] K) -> Int {
    with b = Wr[al](y) { let p = &*y; let a = mk[b](); let acc = 0;
        if p.v < 10 { let k = { let h = a; if coin() { c.ex() } else { () }; h } on_abort { acc = need(p.v); () }; acc } else { 0 } }
}
fn lent[al: Alloc, c: Ex]() -> Int {
    with v = Look(3, 1) { with b = St[al, v](1) { let a = mk[b](); let q = v.vw(); let acc = 0;
        let k = { let h = a; if coin() { c.ex() } else { () }; h } on_abort { acc = *q; () }; acc } }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, K { v: 3 });
    let n = block[al](y) +% payload[al](y) +% over[al](y);
    let m = with c = Catch { arm[al, c](y) };
    with c = Catch { lent[al, c]() }
}

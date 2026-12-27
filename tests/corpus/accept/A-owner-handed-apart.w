// corpus.md §5.K.4 A-owner-handed-apart ✅ R-Spawn: R-owner-handed-writes-fact's neighbours: an arena whose allocator writes a node is handed on beside a handle into its own storage and a borrow of it, a borrow of another region, a callback that reads the node and runs none of its holder's code, and in a struct that borrows elsewhere
// What a value reaches only through the backing is the backing's own, and a callback given neither an owner nor a capability its holder makes runs beside nothing its holder writes (R-Spawn clause 26, decision 16635).
struct K: forget copy { v: Int }
handler Wr<r: region>[up: Alloc](y: Ref[r] K) for Alloc region up shared {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { let y = self.y; y.v = 99; up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct Both: forget { o: &mut Option<Arena>, p: &K }
effect Go { tail op go() -> Unit; }
handler Empties(mut o: &mut Option<Arena>) for Go { tail go() { *self.o = None<Arena>() } }
fn mk[b: Alloc]() -> Option<Arena> { let a = arena[b](); let r = alloc_ref(a, 1); Some<Arena>(a) }
fn own<r: region>(a: &Arena[r], n: Ref[r] K, m: &K) -> Int { let z = alloc_ref(a, 5); n.v +% m.v }
fn other(o: &mut Option<Arena>, m: &K) -> Int { *o = None<Arena>(); m.v }
fn after(o: &mut Option<Arena>, f: fn() -> Int) -> Int { *o = None<Arena>(); f() }
fn both(b: Both) -> Int { let o = b.o; *o = None<Arena>(); b.p.v }
fn cap[g: Go](m: &K) -> Int { g.go(); m.v }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, K { v: 3 });
    let c = arena[al]();
    let k = alloc_ref(c, K { v: 4 });
    with b = Wr[al](y) {
        let e = arena[b]();
        let n = alloc_ref(e, K { v: 1 });
        let r = own(&e, n, &*n);
        let o = mk[b]();
        r = r +% other(&mut o, &*k);
        o = mk[b]();
        r = r +% both(Both { o: &mut o, p: &*k });
        o = mk[b]();
        r = r +% with g = Empties(&mut o) { cap[g](&*k) };
        o = mk[b]();
        r +% after(&mut o, || -> Int { y.v })
    }
}

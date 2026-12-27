// corpus.md §5.S.1 A-callback-given-apart ✅ R-Spawn: R-spawn-callback-given-writer's neighbours: the callee writes the region its parameter names and gives the callback a capability that does not, its caller's or one it makes, and an op whose clause empties an arena runs a callback given nothing
// Only what an instance the callee makes writes inside the callback meets what its captures reach (clause 26, decision 16638).
struct K: forget copy { v: Int }
handler Wr<r: region>[up: Alloc](y: Ref[r] K) for Alloc region up shared {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { let y = self.y; y.v = 99; up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Say { tail op say(n: Int) -> Unit; }
handler Sum(mut n: Int) for Say { tail say(n: Int) { self.n = self.n +% n } }
effect Em { tail op em(o: &mut Option<Arena>, f: fn() -> Int) -> Int; }
handler HE for Em { tail em(o: &mut Option<Arena>, f: fn() -> Int) { *o = None<Arena>(); f() } }
fn mk[b: Alloc]() -> Option<Arena> { let a = arena[b](); let r = alloc_ref(a, 1); Some<Arena>(a) }
fn theirs<r: region>[s: Say](y: Ref[r] K, f: fn[s: Say](Int) -> Unit) -> Unit { y.v = y.v +% 1; f[s](1) }
fn own<r: region>(y: Ref[r] K, f: fn[s: Say](Int) -> Unit) -> Unit { y.v = y.v +% 1; with s = Sum(0) { f[s](1) } }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, K { v: 3 });
    with s = Sum(0) {
        theirs[s](y, fn[s: Say] |n: Int| -> Unit { s.say(n +% y.v) });
        own(y, fn[s: Say] |n: Int| -> Unit { s.say(n +% y.v) })
    };
    with b = Wr[al](y) {
        let o = mk[b]();
        with e = HE { e.em(&mut o, || -> Int { y.v }) }
    }
}

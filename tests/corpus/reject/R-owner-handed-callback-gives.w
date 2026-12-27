// corpus.md §5.K.4 R-owner-handed-callback-gives ❌ R-Spawn: an owner is handed on beside a callback that returns a handle to what the owner's allocator writes when it is released, and one that stores the handle where the code handed both looks
//~ ERROR R-Spawn @22
//~ ERROR R-Spawn @24
// Neither callback runs beside a release, so what they capture lies apart; what their signatures name reaches the code that calls them (R-Spawn clause 26, decision 16639). A-owner-handed-apart has a callback that gives a handle to another region.
//~ UNCHECKED violation fact
struct K: forget copy { v: Int }
handler Wr<r: region>[up: Alloc](y: Ref[r] K) for Alloc region up shared {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { let y = self.y; y.v = 99; up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn need(x: Int) -> Int requires x < 10 { x }
fn mk[b: Alloc]() -> Option<Arena> { let a = arena[b](); let r = alloc_ref(a, 1); Some<Arena>(a) }
fn empty(h: &mut Option<Arena>) -> Unit { *h = None<Arena>() }
fn run(f: fn() -> Unit) -> Unit { f() }
fn gets<r: region>(o: &mut Option<Arena>, f: fn() -> Ref[r] K) -> Int { let y = f(); let p = &*y; if p.v < 10 { run(|| -> Unit { empty(&mut *o) }); need(p.v) } else { 0 } }
fn fills<r: region>(o: &mut Option<Arena>, f: fn(&mut Option<Ref[r] K>) -> Unit) -> Int { let s = None<Ref[r] K>(); f(&mut s); match s { Some(y) => { let p = &*y; if p.v < 10 { run(|| -> Unit { empty(&mut *o) }); need(p.v) } else { 0 } }, None => 0 } }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, K { v: 3 });
    let n = with b = Wr[al](y) { let o = mk[b]();
        gets(&mut o, || -> Ref[a] K { y }) };
    n +% with b = Wr[al](y) { let o = mk[b]();
        fills(&mut o, |s: &mut Option<Ref[a] K>| -> Unit { *s = Some<Ref[a] K>(y) }) }
}

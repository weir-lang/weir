// corpus.md §5.K.208 R-spawn-callback-that-empties-what-a-shared-writer-backs ❌ R-Spawn: `em` is handed the option that owns an arena of `b`, whose `free` writes the node `y`, beside a closure that holds a borrow of that node over a perform that may empty the option
// Found by breaking the self-hosted check: with a mutant of `Walk::together` (beside.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Spawn @17
//~ UNCHECKED violation fact
struct K: forget copy { v: Int }
handler Wr<r: region>[up: Alloc](y: Ref[r] K) for Alloc region up shared {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { let y = self.y; y.v = 99; up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Go { tail op go() -> Unit; }
handler Empties(mut o: &mut Option<Arena>) for Go { tail go() { *self.o = None<Arena>() } }
fn need(x: Int) -> Int requires x < 10 { x }
fn mk[b: Alloc]() -> Option<Arena> { let a = arena[b](); let r = alloc_ref(a, 1); Some<Arena>(a) }
effect Em { tail op em(o: &mut Option<Arena>, f: fn[g: Go]() -> Int) -> Int; }
handler HE for Em { tail em(o: &mut Option<Arena>, f: fn[g: Go]() -> Int) { with g = Empties(o) { f[g]() } } }
fn main[al: Alloc]() -> Int { let a = arena[al](); let y = alloc_ref(a, K { v: 3 }); with b = Wr[al](y) { let o = mk[b](); with e = HE { e.em(&mut o, fn[g: Go] || -> Int { let p = &*y; if p.v < 10 { g.go(); need(p.v) } else { 0 } }) } } }

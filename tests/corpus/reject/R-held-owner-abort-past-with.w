// corpus.md §5.K.4 R-held-owner-abort-past-with ❌ R-Bound: an arena over `b`, held in a slot outside `b`'s `with`: an abort out of it ends `b`, then releases the slot through it
// The normal path refills the slot, so only the abort meets it. A structured exit crossing a `with` left its instance ended; an abort did not (decision 15985): `b`'s `free` read the box its `finally` had freed.
//~ ERROR R-Bound @25
//~ UNCHECKED violation ambient
struct Q: forget copy { x: Int }
struct Op: forget { a: Arena, n: Int }
effect Ex { raise op boom() -> !; }
handler Catch for Ex { raise boom() { 7 } }
handler Bx[up: Alloc](mut c: Box[_] Q) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { self.c.x = self.c.x +% 1; up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
    finally { let c = self.c; destroy[up] c }
}
fn mk[b: Alloc]() -> Arena { let a = arena[b](); let r = alloc_ref(a, Q { x: 1 }); a }
fn eat[al: Alloc, c: Ex]() -> Int {
    let h = Op { a: mk[al](), n: 1 };
    with b = Bx[al](new[al] Q { x: 0 }) {
        h = Op { a: mk[b](), n: 1 };
        if coin() { c.boom() } else { () };
        h = Op { a: mk[al](), n: 1 }
    };
    2
}
fn main[al: Alloc]() -> Int { with c = Catch { eat[al, c]() } }

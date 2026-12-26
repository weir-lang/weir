// corpus.md §5.S.2 A-finally-moved-owner-in-closure ✅ R-Owner: a `finally` moves its arena out of `self` into a local, and closures it writes allocate in it, one inside another and one after a second move
// A closure's copy of `self.a`, moved out, was taken after the copy of `a` and passed for the region's binder, so the region counted as ended inside (R-Owner, R-Escape; decision 16533). The same code over a parameter was accepted.
//~ OUTCOME value 1
struct V: forget copy { x: Int }
effect Go { tail op go() -> Int; }
fn id(g: fn() -> Int) -> Int { g() }
fn put(r: &Arena) -> Int { let v = alloc_ref(r, V { x: 1 }); v.x }
handler Z(a: Arena) for Go {
    tail go() { 1 }
    finally {
        let a = self.a;
        let n = id(|| -> Int { let r = alloc_ref(a, V { x: 1 }); r.x });
        let m = id(|| -> Int { id(|| -> Int { put(&a) }) });
        let b = a;
        let k = id(|| -> Int { with b { let c = rc[b.alloc](5); let k = *c; destroy c; k } });
        destroy b
    }
}
fn main[al: Alloc]() -> Int { with c = Z(arena[al]()) { c.go() } }

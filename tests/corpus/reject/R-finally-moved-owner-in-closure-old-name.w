// corpus.md §5.S.2 R-finally-moved-owner-in-closure-old-name ❌ R-Owner: a closure in a `finally` allocates through `a1` after `let a = a1` handed the arena on: only `a` owns the region
// The neighbour of A-finally-moved-owner-in-closure (decision 16533).
//~ ERROR R-Owner @11
struct V: forget copy { x: Int }
effect Go { tail op go() -> Int; }
fn id(g: fn() -> Int) -> Int { g() }
fn put(r: &Arena) -> Int { let v = alloc_ref(r, V { x: 1 }); v.x }
handler Z(a: Arena) for Go {
    tail go() { 1 }
    finally {
        let a1 = self.a; let a = a1; let n = id(|| -> Int { let r = alloc_ref(a1, V { x: 1 }); r.x });
        destroy a
    }
}
fn main[al: Alloc]() -> Int { with c = Z(arena[al]()) { c.go() } }

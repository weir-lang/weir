// corpus.md §5.D.1 A-handler-owner-field-lent ✅ a clause, a closure in one and `finally` hand a function `&self.r`, an arena or pool the handler's state holds or borrows: the callee allocates in the instance's region
// `weir build` refused each call before decision 16536 ("`r` names no region"), though not a `let` of the same borrow.
//~ OUTCOME value 40
struct V: forget copy { x: Int }
effect G { tail op g() -> Int; }
fn put(r: &Arena, x: Int) -> Int { let v = alloc_ref(r, V { x: x }); v.x }
fn brand<r: region>(o: &Arena[r], x: Int) -> Int { let v = alloc_ref(o, V { x: x }); v.x }
fn on(r: &Arena, x: Int) -> Int { put(r, x) }
fn node[pn: Panic](p: &Pool[_; V], x: Int) -> Int { let g = gen_new(*p, V { x: x }); gen_get[pn](g).x }

handler Own(r: Arena, mut n: Int) for G {
    tail g() {
        let f = || -> Int { put(&self.r, 4) };
        self.n = put(&self.r, 1) +% brand(&self.r, 2) +% on(&self.r, 3) +% f();
        self.n
    }
    finally { let k = put(&self.r, 5); let r = self.r; destroy r }
}
handler Lent<s: region>(r: &Arena[s]) for G { tail g() { put(self.r, 10) } }
handler Nodes[pn: Panic](p: Pool[_; V]) for G {
    tail g() { node[pn](&self.p, 20) }
    finally { let p = self.p; destroy p }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let a = with z = Own(arena[al](), 0) { z.g() };
    let o = arena[al]();
    let b = with z = Lent(&o) { z.g() };
    destroy o;
    let c = with z = Nodes[pn](pool[al]()) { z.g() };
    a +% b +% c
}

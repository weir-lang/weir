// corpus.md §5.S.1 A-cap-apart-by-type ✅ R-Spawn: beside a writer of a node, in the same region: a capability whose clause runs a callback over state of another type, a boxed closure that captured a borrow of another type, an arena over a counting allocator with a handle to another type; and an executor whose op takes only a `held` task, beside a writer of its counter's type
// Two handles meet only where their payloads are one type (R-Spawn clause 27, decision 16644), and a clause only makes a task of a `held` argument. R-cap-handed-beside-writer, R-dyn-called-with-a-writer and R-owner-handed-writes-fact have one type.
struct K: forget copy { v: Int }
struct Lim: forget copy { n: u8 }
effect Go { tail op go() -> Unit; }
effect Visit { tail op visit(f: fn() -> Unit) -> Int; }
effect Fork { tail op fork(f: held fn() -> Unit) -> Unit; once op pause() -> Unit; }
handler Set<r: region>(y: Ref[r] K) for Go shared { tail go() { let y = self.y; y.v = y.v +% 1 } }
handler Holds<r: region>(l: Ref[r] Lim, b: &Lim) for Visit { tail visit(f: fn() -> Unit) { let l = self.l; let n = l.n; f(); if n == l.n { 1 } else { 0 } } }
handler Counts<r: region>[up: Alloc](y: Ref[r] K) for Alloc region up shared {
    tail alloc(l: Layout) { let y = self.y; y.v = y.v +% 1; up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
handler Exec<r: region>(s: Slots[Unit, once], y: Ref[r] K) for Fork cross {
    tail fork(f: fn() -> Unit) { let y = self.y; y.v = y.v +% 1; slot_push_ready(self.s, task(f)) }
    once pause() cont k { slot_push_ready(self.s, k) }
    finally { loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } }; slot_drop(self.s) }
}
fn joins[g: Visit, w: Go]() -> Int { g.visit(|| -> Unit { w.go() }) }
fn uses<r: region>(e: &Arena, l: Ref[r] Lim, b: &Lim) -> Int { let z = alloc_ref(e, 1); if l.n == b.n { *z } else { 0 } }
fn forks[t: Fork, w: Go]() -> Unit { t.fork(|| -> Unit { () }); w.go() }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, K { v: 3 });
    let c = alloc_ref(a, K { v: 0 });
    let l = alloc_ref(a, Lim { n: 2u8 });
    let b = &*l;
    let d = dyn[al] & fn[g: Go] || -> Int { let n = b.n; g.go(); if n == b.n { 1 } else { 0 } };
    let n = with w = Set(y) { let m = with g = Holds(l, b) { joins[g, w]() +% g.visit(|| -> Unit { y.v = 7 }) }; m +% d[w]() };
    destroy[al] d;
    n = n +% with k = Counts[al](y) { let e = arena[k](); uses(&e, l, b) };
    with w = Set(y) { with t = Exec(slots[al](), c) { forks[t, w]() } };
    n
}

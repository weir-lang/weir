// corpus.md §5.S.1 R-cap-hands-borrow-beside-writer ❌ R-Spawn: a function is handed a capability that lends a callback a borrow of the node its state holds, or answers a handle to it, beside another capability whose clause writes the node
//~ ERROR R-Spawn @30
//~ ERROR R-Spawn @32
// The callback takes the borrow for frozen, and a task that holds the handle runs beside the write (R-Spawn clauses 25 and 27, decision 16640).
//~ UNCHECKED violation fact
struct K: forget copy { v: Int }
effect Go { tail op go() -> Unit; }
effect Lend { tail op lend(f: fn(&K) -> Int) -> Int; }
effect Get<T> { tail op get() -> T; }
effect Tasks { once op yield_now() -> Unit; tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Exec(s: Slots[Unit, once]) for Tasks shared cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally { loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } }; slot_drop(self.s) }
}
handler Set<r: region>(y: Ref[r] K) for Go shared { tail go() { let y = self.y; y.v = 99 } }
handler Lends<r: region>(y: Ref[r] K) for Lend shared { tail lend(f: fn(&K) -> Int) { let y = self.y; f(&*y) } }
handler Const<r: region>(y: Ref[r] K) for Get<Ref[r] K> shared { tail get() { self.y } }
fn need(x: Int) -> Int requires x < 10 { x }
fn frozen[w: Go, g: Lend]() -> Int { g.lend(|p: &K| -> Int { if p.v < 10 { w.go(); need(p.v) } else { 0 } }) }
fn races<r: region>[al: Alloc, w: Go, g: Get<Ref[r] K>]() -> Unit {
    let y = g.get();
    with t = Exec(slots[al]()) { t.spawn(|| -> Unit { let k = y.v; () }); t.yield_now(); w.go() }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, K { v: 3 });
    with w = Set(y) {
        let n = with g = Lends(y) {
            frozen[w, g]() };
        with g = Const(y) {
            races[al, w, g]() };
        n
    }
}

// corpus.md §5.K.4 R-owner-in-state-writes-fact ❌ R-EntryFact, R-Spawn: a handler's clause or `finally` empties the slot its state borrows, running the `free` clause of the arena's allocator, which writes what the code around it relies on or a task reads
//~ ERROR R-EntryFact @25
//~ ERROR R-Spawn @30
// The instance enters the backing its state brings and never said it writes what that writes (R-Spawn clauses 13, 26, decision 16636). Its perform is one point, its `with`'s exit another.
//~ UNCHECKED violation data-race
struct K: forget copy { v: Int }
handler Wr<r: region>[up: Alloc](y: Ref[r] K) for Alloc region up shared {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { let y = self.y; y.v = 99; up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Tasks { once op yield_now() -> Unit; tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Exec(s: Slots[Unit, once]) for Tasks shared cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally { loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } }; slot_drop(self.s) }
}
effect Go { tail op go() -> Unit; }
handler Empties(mut o: &mut Option<Arena>) for Go { tail go() { *self.o = None<Arena>() } }
handler Late(mut o: &mut Option<Arena>) for Go { tail go() { () } finally { *self.o = None<Arena>() } }
fn need(x: Int) -> Int requires x < 10 { x }
fn mk[b: Alloc]() -> Option<Arena> { let a = arena[b](); let r = alloc_ref(a, 1); Some<Arena>(a) }
fn performed<r: region>[al: Alloc](y: Ref[r] K) -> Int {
    with b = Wr[al](y) { let o = mk[b](); with g = Empties(&mut o) { let p = &*y;
        if p.v < 10 { g.go(); need(p.v) } else { 0 } } }
}
fn left<r: region>[al: Alloc](y: Ref[r] K) -> Unit {
    with b = Wr[al](y) { let o = mk[b](); with t = Exec(slots[al]()) {
        t.spawn(|| -> Unit { let k = y.v; () });
        with g = Late(&mut o) { t.yield_now() } } }
}
fn main[al: Alloc]() -> Int { let a = arena[al](); let y = alloc_ref(a, K { v: 3 }); left[al](y); y.v = 3; performed[al](y) }

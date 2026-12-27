// corpus.md §5.K.4 R-owner-handed-races-task ❌ R-Spawn: a function handed a slot and a handle to what its arena's allocator writes empties the slot beside a task that reads through the handle, itself or by the callback it is handed
//~ ERROR R-Spawn @29
//~ ERROR R-Spawn @31
// The function sees no write; the hand-over does (R-Spawn clause 26, decision 16635).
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
fn mk[b: Alloc]() -> Option<Arena> { let a = arena[b](); let r = alloc_ref(a, 1); Some<Arena>(a) }
fn beside<r: region>[al: Alloc](o: &mut Option<Arena>, y: Ref[r] K) -> Unit {
    with t = Exec(slots[al]()) { t.spawn(|| -> Unit { let k = y.v; () }); t.yield_now(); *o = None<Arena>() }
}
fn reads[al: Alloc](o: &mut Option<Arena>, f: fn() -> Int portable) -> Unit {
    with t = Exec(slots[al]()) { t.spawn(|| -> Unit { let k = f(); () }); t.yield_now(); *o = None<Arena>() }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, K { v: 3 });
    with b = Wr[al](y) { let o = mk[b]();
        beside[al](&mut o, y) };
    with b = Wr[al](y) { let o = mk[b]();
        reads[al](&mut o, || -> Int { y.v }) };
    y.v
}

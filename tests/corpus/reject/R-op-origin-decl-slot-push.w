// corpus.md §5.D.1 R-op-origin-decl-slot-push ❌ R-HandOut, W-Type
// A continuation whose answer declares `{x}` cannot enter a `Slots[&Int, once]` table: the slot element type does not declare the origin, so the `slot_push_ready` is rejected, as the queue push is. `finally` resumes a continuation taken from the table with `&self.n`, which may be `pick`'s, whose `-> &{x} Int` leaves the state out: R-HandOut at the clause (decision 647).
//~ ERROR R-HandOut @8
//~ ERROR W-Type @8
effect Pick { once op pick(x: &Int) -> &{x} Int; }
handler Bump[up: Alloc] for Alloc shared region up { tail alloc(l: Layout) { up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
handler G(n: Int, s: Slots[&Int, once]) for Pick {
    once pick(x: &Int) cont k { slot_push_ready(self.s, k) }
    finally {
        if slot_next(self.s) { let k2 = slot_take(self.s); resume k2(&self.n); slot_done(self.s) } else { () };
        slot_drop(self.s)
    }
}
fn main[al: Alloc]() -> Int {
    with b = Bump[al] { let v = 5; with g = G(9, slots[b]()) { let w = g.pick(&v); () } };
    0
}

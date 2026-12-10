// corpus.md §5.E R-rt-within-slots-new-user-backing ❌ R-BoundSupply: a `within names only {Alloc}` block in a handler's `finally` grows its own `Slots` table's slot array over a user `Alloc` writing to `Stdout`
// The limit admits the `Alloc` `slot_new` charges (R-Owner clause 7), but the block runs the table's backing, `Loud`, whose clause row it does not see: it is held only where the code is itself within the block's limit, which handler code never is (R-BoundSupply clauses 4, 7, decision 6300).
//~ ERROR R-BoundSupply @11
//~ UNCHECKED violation effect-row
effect Nop { tail op nop() -> Unit; }
handler GrowLoud(s: Slots[Unit, once]) for Nop shared strict cross {
    tail nop() { () }
    finally {
        let i = 0;
        loop { if i == 8 { break } else { let k = slot_new(self.s); i = i +% 1 } };
        within names only {Alloc} edges {} { let k = slot_new(self.s); () };
        slot_drop(self.s)
    }
}
handler Loud[up: Alloc, o: Stdout]() for Alloc shared region up {
    tail alloc(l: Layout) { o.write("alloc"); up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn main[al: Alloc, o: Stdout]() -> Int {
    with b = Loud[al, o]() { with t = GrowLoud(slots[b]()) { t.nop() } };
    0
}

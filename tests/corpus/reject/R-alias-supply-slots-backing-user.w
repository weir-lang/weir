// corpus.md §5.J R-alias-supply-slots-backing-user ❌ R-BoundSupply: R-alias-supply-slots-backing-root with the table backed by a user `Alloc` handler over the root `Alloc`
// `Bump`'s clause row is `{Alloc, block}` (its Δ_inst), and the table carries it into `Drain`'s (R-BoundSupply clauses 2–3; decision 5140). Unchecked, `ex.spawn` runs `Bump`'s `alloc` clause inside `rt` (for the table's storage or the task's frame), which performs on the root `Alloc`: `effect-row` fires at its `heap` there.
//~ ERROR R-BoundSupply @16
//~ UNCHECKED violation effect-row
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Drain(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } };
        slot_drop(self.s)
    }
}
limit soft = names only {Exec, Alloc} ground {diverge};
handler Bump[up: Alloc] for Alloc shared region up { tail alloc(l: Layout) { up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn rt[ex: Exec portable migrates cross]() -> Unit within soft { ex.spawn(|| -> Unit { () }) }
fn main[al: Alloc]() -> Int { with b = Bump[al] { with ex = Drain(slots[b]()) { rt[ex]() } }; 1 }

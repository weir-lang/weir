// corpus.md §5.J R-alias-supply-slots-backing-inst ❌ R-BoundSupply: R-alias-supply-slots-backing-root with the executor in the Δ_inst of the handler supplied
// `Fwd`'s clause row is closed over its Δ_inst's, which holds `Drain`'s table's backing, the root `Alloc` (R-BoundSupply clause 3; decision 5140). The limit names `Go`, so declaring `g` is no R-Residual. Unchecked, `task` takes the frame inside `rt`: effect-row.
//~ ERROR R-BoundSupply @17
//~ UNCHECKED violation effect-row
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Drain(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } };
        slot_drop(self.s)
    }
}
limit soft = names only {Exec, Alloc, Go} ground {diverge};
effect Go { tail op go() -> Unit; }
handler Fwd[ex: Exec] for Go { tail go() { ex.spawn(|| -> Unit { () }) } }
fn rt[g: Go]() -> Unit within soft { g.go() }
fn main[al: Alloc]() -> Int { with ex = Drain(slots[al]()) { with g = Fwd[ex] { rt[g]() } }; 1 }

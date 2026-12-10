// corpus.md §5.K.147 R-held-move-block-guard-row ❌ R-BoundSupply: R-held-move-canonical-consumer-row's neighbour: a block guard that discards the moved value runs no canonical consumer, so the caller's row holds no `foreign`, but the executor supplied to it takes task frames from the root `Alloc`
// `go` names `Tx`, whose canonical consumer calls an extern, but no guard of its runs that consumer (decision 1131): no R-Residual. `Drain`'s `Slots` table carries its backing, the root `Alloc` (row `{block}`), into `Drain`'s clause row (R-BoundSupply clause 2), so the capability supplied for `ex` leaves `quiet`, which no limit naming `Exec` but not `block` admits: accepted (value 1) until decision 5140. Unchecked, `task` takes the frame of `go`'s task from the root `Alloc` inside `rt`: effect-row. (kills `src/check/index.rs` `replace match guard … Guard::Canonical … with true in call_graph`, which gives every closure the consumers of the structs its unit names, and so adds R-Residual)
//~ ERROR R-BoundSupply @32
//~ UNCHECKED violation effect-row
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Drain(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                cancel k;
                slot_done(self.s)
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
extern "C" fn log_c(n: Int) -> Int { n }
#[on_abort = rollback]
struct Tx: linear {}
fn rollback(tx: Tx) -> Unit { log_c(1); discard tx }
limit quiet = names only {Alloc, Fatal, Panic, Exec} ground {diverge};
fn go[ex: Exec portable migrates cross]() -> Unit {
    let tx = Tx {};
    ex.spawn(move(tx on_abort { discard tx }) || -> Unit { discard tx })
}
fn rt[ex: Exec portable migrates cross]() -> Unit within quiet { go[ex]() }
fn main[al: Alloc]() -> Int {
    with ex = Drain(slots[al]()) { rt[ex]() };
    1
}

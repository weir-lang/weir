// corpus.md §5.K.147 R-held-move-canonical-consumer-row ❌ R-Residual: a caller within a row without `foreign` calls a function whose `move(…)` list guards a value by its canonical consumer, which calls an extern
// `move(tx on_abort tx)` runs `rollback` when the task is cancelled before it starts (R-Held clause 9), so `go`'s call-graph edges reach the consumers of the structs it names, as a canonical `on_abort` does (R-NoAmbient clause 2): `rt`'s row holds `foreign` (decision 1131). Since decision 5140 `Drain`'s clause row also holds its table's backing, the root `Alloc` (`block`), which leaves `quiet` (R-BoundSupply clause 2, as R-held-move-block-guard-row). The `effect-row` monitor sees only what a run does inside the limited call (core.md §8.22): the unchecked run reaches no `foreign` there, but `task` takes the task's frame from the root `Alloc` inside `rt`. (kills `src/check/index.rs` `replace match guard … Guard::Canonical … with false in call_graph`)
//~ ERROR R-Residual @31
// `rt` declares `ex: Exec`, which `quiet` excludes (R-Residual @31), so the supply of `Drain` at line 33 is not reported again: R-BoundSupply holds a charged capability's clause row only where the limit admits its atom (clause 7; decision 6441).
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
limit quiet = names only {Alloc, Fatal, Panic} ground {diverge};
fn go[ex: Exec portable migrates cross]() -> Unit {
    let tx = Tx {};
    ex.spawn(move(tx on_abort tx) || -> Unit { discard tx })
}
fn rt[ex: Exec portable migrates cross]() -> Unit within quiet { go[ex]() }
fn main[al: Alloc]() -> Int {
    with ex = Drain(slots[al]()) { rt[ex]() };
    1
}

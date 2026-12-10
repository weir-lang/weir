// corpus.md §5.M.2 R-canonical-consumer-aborts ❌ R-OnAbort

// The canonical consumer runs as cleanup: it cannot abort through a capability it receives. `rollback` throws through `t`, whose `throw` is supplied as `raise`, so the canonical guard is an A edge (decision 341; A-canonical-consumer-tail-only is the consumer that only receives `t`). Unchecked, the consumer's throw escapes the cleanup.
//~ ERROR R-OnAbort @11
//~ UNCHECKED violation cleanup-escape
#[on_abort = rollback]
struct Tx: linear {}
fn rollback[t: Throw](tx: Tx) -> Unit { discard tx; t.throw("rollback") }
fn main[t: Throw]() -> Unit {
    let tx = Tx {};
    let n = t.throw("x") on_abort tx;
    rollback[t](tx)
}

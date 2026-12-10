// corpus.md §5.W.3 R-entry-fact-canonical-consumer ❌ R-EntryFact: a canonical guard calls its consumer at its expression's abort points, so the consumer's entry facts must hold there
// `rollback` requires `0 < tx.k`, and `tx.k` is 0 when `c.throw` aborts and the guard calls `rollback(tx)`; unchecked, the `fact` monitor fires at its entry (decision 691).
//~ ERROR R-EntryFact @13
//~ UNCHECKED violation fact
#[on_abort = rollback]
struct Tx: linear { k: u32 }
fn rollback(tx: Tx) -> Unit requires 0u32 < tx.k { let z = div_proved(10u32, tx.k); discard tx }
fn commit(tx: Tx) -> Unit { discard tx }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main() -> u32 {
    with c = Catch {
        let tx = Tx { k: 0u32 };
        c.throw("x") on_abort tx;
        commit(tx)
    };
    0u32
}

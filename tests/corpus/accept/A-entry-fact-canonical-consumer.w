// corpus.md §5.W.3 A-entry-fact-canonical-consumer ✅ R-EntryFact: a canonical guard's consumer is entered with the entry facts that hold where its expression aborts
// `0 < tx.k` holds before `c.throw`, which writes nothing, so it holds where the guard calls `rollback(tx)` (decision 691). Value 0, trace `rollback`.
//~ OUTCOME value 0
//~ TRACE rollback
#[on_abort = rollback]
struct Tx: linear { k: u32 }
fn rollback(tx: Tx) -> Unit requires 0u32 < tx.k { let z = div_proved(10u32, tx.k); event("rollback"); discard tx }
fn commit(tx: Tx) -> Unit { discard tx }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main() -> u32 {
    with c = Catch {
        let tx = Tx { k: 1u32 };
        if 0u32 < tx.k {
            c.throw("x") on_abort tx;
            commit(tx)
        } else { commit(tx) }
    };
    0u32
}

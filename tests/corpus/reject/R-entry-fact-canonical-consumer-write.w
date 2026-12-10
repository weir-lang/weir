// corpus.md §5.W.3 R-entry-fact-canonical-consumer-write ❌ R-EntryFact: a canonical consumer's entry facts are checked on the facts its guarded expression keeps
// `0 < tx.k` holds before `both(…)`, whose first argument sets `tx.k` to 0 before `c.throw` aborts and the guard calls `rollback(tx)`; unchecked, the `fact` monitor fires at its entry (decision 691).
//~ ERROR R-EntryFact @15
//~ UNCHECKED violation fact
#[on_abort = rollback]
struct Tx: linear { k: u32 }
fn rollback(tx: Tx) -> Unit requires 0u32 < tx.k { let z = div_proved(10u32, tx.k); discard tx }
fn commit(tx: Tx) -> Unit { discard tx }
handler Catch for Throw { raise throw(m: Str) { () } }
fn both(a: Unit, b: Unit) -> Unit { () }
fn main() -> u32 {
    with c = Catch {
        let tx = Tx { k: 1u32 };
        if 0u32 < tx.k {
            both({ tx.k = 0u32; () }, c.throw("x")) on_abort tx;
            commit(tx)
        } else { commit(tx) }
    };
    0u32
}

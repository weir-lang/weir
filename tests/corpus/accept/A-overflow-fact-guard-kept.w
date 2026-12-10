// corpus.md §5.W.1 A-overflow-fact-guard-kept ✅ R-OverflowFact: an `on_abort` block keeps the facts its expression writes nothing of
// `both(…)` writes `n` before `c.throw` aborts, not `d.k`, so `0 < d.k` still holds where the block runs and `div_proved(10u32, d.k)` is accepted (decision 690). Value 1.
//~ OUTCOME value 1
struct M: forget { k: u32 }
handler Catch for Throw { raise throw(m: Str) { () } }
fn both(a: Unit, b: Unit) -> Unit { () }
fn main() -> u32 {
    let d = M { k: 1u32 };
    let n = 0u32;
    with c = Catch {
        if 0u32 < d.k {
            both({ n = 1u32; () }, c.throw("x")) on_abort {
                let z = div_proved(10u32, d.k);
            };
        } else { () };
    };
    n
}

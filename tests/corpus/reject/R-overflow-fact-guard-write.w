// corpus.md §5.W.1 R-overflow-fact-guard-write ❌ R-OverflowFact: an `on_abort` block runs at its expression's abort points, so it keeps no fact about what that expression writes
// `0 < d.k` holds before `both(…)`, whose first argument sets `d.k` to 0 before `c.throw` aborts and the block runs, so `div_proved(10u32, d.k)` has no fact; unchecked, it divides by 0 and the `fact` monitor fires (decision 690).
//~ ERROR R-OverflowFact @13
//~ UNCHECKED violation fact
struct M: forget { k: u32 }
handler Catch for Throw { raise throw(m: Str) { () } }
fn both(a: Unit, b: Unit) -> Unit { () }
fn main() -> u32 {
    let d = M { k: 1u32 };
    with c = Catch {
        if 0u32 < d.k {
            both({ d.k = 0u32; () }, c.throw("x")) on_abort {
                let z = div_proved(10u32, d.k);
            };
        } else { () };
    };
    0u32
}

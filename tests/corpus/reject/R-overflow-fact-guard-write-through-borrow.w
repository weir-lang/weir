// corpus.md §5.K.57 R-overflow-fact-guard-write-through-borrow ❌ R-OverflowFact: an `on_abort` block keeps no fact about a field read through a borrow when its expression writes
// `0 < r.k` holds before `both(…)`, whose first argument sets `r.k` to 0 through `r` before `c.throw` aborts and the block runs; `both(…)` is not `inert`, so every field read through a borrow is forgotten and `div_proved(10u32, r.k)` has no fact; unchecked, it divides by 0 and the `fact` monitor fires (decision 690). (kills `delete ! in Checker<'p>::forget_ahead`)
//~ ERROR R-OverflowFact @14
//~ UNCHECKED violation fact
struct M: forget { k: u32 }
handler Catch for Throw { raise throw(m: Str) { () } }
fn both(a: Unit, b: Unit) -> Unit { () }
fn main() -> u32 {
    let d = M { k: 1u32 };
    let r = &mut d;
    with c = Catch {
        if 0u32 < r.k {
            both({ r.k = 0u32; () }, c.throw("x")) on_abort {
                let z = div_proved(10u32, r.k);
            };
        } else { () };
    };
    0u32
}

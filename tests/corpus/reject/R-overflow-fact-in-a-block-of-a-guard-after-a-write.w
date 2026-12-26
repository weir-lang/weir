// corpus.md §5.K.208 R-overflow-fact-in-a-block-of-a-guard-after-a-write ❌ R-OverflowFact: the guard runs after `d.k` was written, and divides by it in a block of its own
// Found by breaking the self-hosted check: with a mutant of `proves` (install.weir) it told otherwise, and no other case showed it.
//~ ERROR R-OverflowFact @13
//~ UNCHECKED violation fact
struct M: forget { k: u32 }
handler Catch for Throw { raise throw(m: Str) {} }
fn both(a: Unit, b: Unit) -> Unit {}
fn main() -> u32 {
    let d = M { k: 1u32 };
    with c = Catch {
        if 0u32 < d.k {
            both({ d.k = 0u32; }, c.throw("x")) on_abort {
                { let z = div_proved(10u32, d.k); };
            };
        } else {};
    };
    0
}

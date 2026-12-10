// corpus.md §5.J R-envelope-let-edges-limit-plus-y ❌ R-Envelope: A-envelope-let-edges-limit with the closure bound to the limited `let` suspending to `HY` (decision 13748)
// The closure's edges {A, S} are outside the `let`'s limit, checked where it is bound (R-Envelope clause 12). Unchecked, `effect-row` fires where the call of `c` performs `y`.
//~ ERROR R-Envelope @9
//~ UNCHECKED violation effect-row
// --- shared setup ---
effect Y { once op y() -> Int; }
handler HY for Y { once y() cont k { resume k(1) } }
fn main() -> Int {
    with z = HY { let c: fn() -> Int within edges {} = || -> Int { z.y() }; c() +% z.y() }
}

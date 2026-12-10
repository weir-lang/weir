// corpus.md §5.J R-envelope-let-edges-limit ❌ R-Envelope: a `let` typed `fn() -> Int within edges {}` is bound to a closure suspending to a `once` handler, then called (decision 13748)
// A closure meets a typed `let`'s limit where it is bound, its edges the limit's as a parameter's are (R-Envelope clause 12). Before, the binding entered only the limit's names and ground. Unchecked, `effect-row` fires where the call of `c` performs `y`.
//~ ERROR R-Envelope @9
//~ UNCHECKED violation effect-row
// --- shared setup ---
effect Y { once op y() -> Int; }
handler HY for Y { once y() cont k { resume k(1) } }
fn main() -> Int {
    with z = HY { let c: fn() -> Int within edges {} = || -> Int { z.y() }; c() }
}

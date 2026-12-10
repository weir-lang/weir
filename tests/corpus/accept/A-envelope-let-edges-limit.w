// corpus.md §5.J A-envelope-let-edges-limit ✅ R-Envelope: R-envelope-let-edges-limit's `let` bound to a closure that takes no edge, the suspension performed beside its call (decision 13748)
// The closure's edges are within the `let`'s limit (R-Envelope clause 12); `y` performed outside the closure is the caller's edge. Value 3.
//~ OUTCOME value 3
// --- shared setup ---
effect Y { once op y() -> Int; }
handler HY for Y { once y() cont k { resume k(1) } }
fn main() -> Int {
    with z = HY { let c: fn() -> Int within edges {} = || -> Int { 2 }; c() +% z.y() }
}

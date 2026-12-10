// corpus.md §5.J R-envelope-trait-op-edges-limit ❌ R-Envelope: a `let`-bound closure supplied for a trait op's parameter declared `within realtime` (edges {A}) calls a function that suspends (decision 13745)
// A trait op's declaration binds its canonical clause as any op's does (R-Envelope clause 12): the closure's edges through `cal`'s summary are checked against the limit's edges where the closure is supplied. Unchecked, `effect-row` fires where the clause calls the closure.
//~ ERROR R-Envelope @13
//~ UNCHECKED violation effect-row
// --- shared setup ---
effect Tr<Self_> { tail op go(__self: &Self_, f: fn() -> Int within realtime) -> Unit; }
handler TrInt for Tr<Int> { tail go(__self: &Int, f: fn() -> Int) { let v = f(); () } }
canon Tr<Int> = TrInt;
effect Y { once op y() -> Int; }
handler HY for Y { once y() cont k { resume k(1) } }
fn cal[z: Y]() -> Int { z.y() }
fn main() -> Int {
    with z = HY { let x = 1; with h = canon Tr<Int> { let c = || -> Int { cal[z]() }; h.go(&x, c) } };
    1
}

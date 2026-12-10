// corpus.md §5.J R-envelope-op-edges-limit-passed-on ❌ R-Envelope: a function passes its callback parameter on to an op parameter declared `within edges {S}`; its caller's closure aborts through a `fallible` op (decision 13745)
// A callback passed on takes the declared envelope where it is handed to the op, as it takes a callee's (R-Envelope clauses 4, 12): `pass` infers `{S}` for `g`, and the closure `main` supplies is checked against it at the call of `pass`. Before, `g` kept {A, S}. Unchecked, `effect-row` fires where the abort to `HA` leaves the closure the clause runs.
//~ ERROR R-Envelope @12
//~ UNCHECKED violation effect-row
// --- shared setup ---
effect E { tail op go(f: fn() -> Int within edges {S}) -> Unit; }
handler H for E shared { tail go(f: fn() -> Int) { let v = f(); () } }
effect Ab { fallible op ab() -> Int; }
handler HA for Ab { fallible ab() { abort(7) } }
fn pass[h: E](g: fn() -> Int) -> Unit { h.go(g) }
fn main() -> Int {
    with za = HA { with h = H { pass[h](|| -> Int { za.ab() }) }; 1 }
}

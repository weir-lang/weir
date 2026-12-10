// corpus.md §5.K.203 R-bound-unknown-name-still-bounds ❌ W-Name, R-Residual: a `limit` item naming an unknown limit still limits by its other terms, the unknown name standing for the unlimited limit
// (kills `src/check/index.rs:3700:58: replace == with != in bound_items`; decision 6235) `nosuch` is no limit (W-Name), so `b` is `names only {} ground {}` met with the unlimited limit, and `f`'s `l: Log` is outside it (R-Residual). The mutant took every name for declared when any other item was (the prelude declares several), so `b` waited on `nosuch` and was left out, standing for the unlimited limit: R-Residual went. Static only.
//~ ERROR W-Name @8
//~ ERROR R-Residual @9
// --- shared setup ---
effect Log { tail op log() -> Unit; }
handler L for Log { tail log() { event("log") } }
limit b = nosuch + names only {} ground {};
fn f[l: Log]() -> Unit within b { l.log() }
fn main() -> Unit {
    with l = L { f[l]() }
}

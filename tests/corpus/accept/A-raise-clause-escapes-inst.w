// corpus.md §5.Q A-raise-clause-escapes-inst ✅ `handler Relay[o: Oops] for Boom { raise boom() { event("relay"); o.oops() } }`: a `raise` clause aborts through its handler's capability

// The `raise` clause runs at `b`'s `with` and aborts through Δ_inst capability `o` to `Catch`. Inside W₂ and covered by `kw_check_sound` since decision 349, which took the clause's escapes from its
// quiet check rather than the muted precheck (the `RaiseLocal` side condition excluded it before). Value 7.
//~ OUTCOME value 7
//~ TRACE relay
effect Oops { raise op oops() -> !; }
handler Catch for Oops { raise oops() { 7 } }
effect Boom { raise op boom() -> !; }
handler Relay[o: Oops] for Boom { raise boom() { event("relay"); o.oops() } }
fn main() -> Int {
    with o = Catch { with b = Relay[o] { b.boom() } }
}

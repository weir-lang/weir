// corpus.md §5.Q R-raise-clause-escapes-inst-live ❌ W-ExplicitDrop `let x = Res {}; let v = with b = Relay[o] { b.boom() }; destroy x; v`, `Relay`'s `raise` clause aborting through `o`

// The `raise` clause's abort through Δ_inst capability `o` is an escape of `b`'s `with` (`WithFacts.esc`), taken from the clause's quiet check since decision 349; `x` is live and unguarded across it
// (explicit-drop monitor when the clause's abort crosses `x`'s scope).
//~ ERROR W-ExplicitDrop @15
//~ UNCHECKED violation explicit-drop
struct Res: destruct {} drop { event("drop") }
effect Oops { raise op oops() -> !; }
handler Catch for Oops { raise oops() { 7 } }
effect Boom { raise op boom() -> !; }
handler Relay[o: Oops] for Boom { raise boom() { event("relay"); o.oops() } }
fn main() -> Int {
    with o = Catch {
        let x = Res {};
        let v = with b = Relay[o] { b.boom() };
        destroy x;
        v
    }
}

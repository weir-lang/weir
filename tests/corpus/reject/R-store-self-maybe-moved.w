// corpus.md §5.O.2 R-store-self-maybe-moved ❌ R-Store: a clause stores into the handler's state a borrow of a clause local that one arm of an `if` moved and the other did not
// Decision 3651 (hole, found by review of decision 3650). `m` borrows `self.s`, so `m.r = …` lands in the handler's state, which outlives the clause; after the `if` both `a` and `b` are unowned, but on the `false` path the stored borrow points at the live `a`, and `gain_origins` skipped every unowned node as reported where it was read. `get` reads it after `put`'s clause ended. Borrow-liveness monitor.
//~ ERROR R-Store @14
//~ UNCHECKED violation borrow-liveness
struct P: forget { x: Int }
struct S: forget { r: &P }
fn eat(p: P) -> Int { p.x }
effect E { tail op put(c: Bool) -> Unit; tail op get() -> Int; }
handler H(mut s: S) for E {
    tail put(c: Bool) {
        let a = P { x: 7 };
        let b = P { x: 9 };
        let m = &mut self.s;
        m.r = if c { eat(a); &b } else { eat(b); &a };
    }
    tail get() { self.s.r.x }
}
fn main() -> Int {
    let z = P { x: 1 };
    with h = H(S { r: &z }) { h.put(coin()); h.get() }
}

// corpus.md §5.O.2 R-handout-abort-maybe-moved ❌ R-HandOut: an `abort` value borrows a clause local that one arm of an `if` moved and the other did not
// Decision 3650 (hole, found by proof). Ownership is joined by AND, so after the `if` both `a` and `b` are unowned, but on the `false` path `a` is alive and the value borrows it; the `abort` value leaves the clause before its scope ends, so no scope end judges it, and `handed_value` skipped every unowned node as reported where it was read. Borrow-liveness monitor.
//~ ERROR R-HandOut @12
//~ UNCHECKED violation borrow-liveness
struct P: forget { x: Int }
fn eat(p: P) -> Int { p.x }
effect E { fallible op peek(c: Bool) -> Unit; }
handler H for E {
    fallible peek(c: Bool) {
        let a = P { x: 7 };
        let b = P { x: 9 };
        abort(if c { eat(a); &b } else { eat(b); &a })
    }
}
fn main() -> Int {
    let z = P { x: 1 };
    let r = with h = H { h.peek(coin()); &z };
    r.x
}

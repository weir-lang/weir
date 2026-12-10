// corpus.md §5.L.3 A-rec-callback-envelope ✅ R-Envelope

// `rec` passes `g` to itself; the greatest fixpoint admits A, as for the non-recursive version (`unwind "x"`).
//~ OUTCOME unwind "x"
fn rec(n: Int, g: fn() -> Unit) -> Unit { if n == 0 { g() } else { rec(n -% 1, g) } }
fn main[t: Throw]() -> Unit {
    rec(3, || -> Unit { t.throw("x") })
}
//| fn rec(n: Int, g: fn() -> Unit) -> Unit { if n == 0 { g() } else { rec(n - 1, g) } }
//| rec(3, || -> Unit { t.throw("x") })

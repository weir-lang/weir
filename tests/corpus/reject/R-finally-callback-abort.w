// corpus.md §5.K.6 R-finally-callback-abort ❌ R-Envelope

// `finally` may abort, so the callback the body calls must not: its abort would run `finally` as cleanup (cleanup-escape monitor).
//~ ERROR R-Envelope @11
//~ UNCHECKED violation cleanup-escape
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
effect Nop { tail op nop() -> Unit; }
handler H[t: Throw] for Nop { tail nop() { () } finally { t.throw("fin") } }
fn helper[t: Throw](g: fn() -> Unit) -> Unit { with h = H[t] { g() } }
fn main() -> Unit {
    with t = Catch { with u = Catch { helper[t](|| -> Unit { u.throw("x") }) } }
}
//| handler H[t: Throw] for Nop { tail nop() { () } finally { t.throw("fin") } }
//| fn helper[t: Throw](g: fn() -> Unit) -> Unit { with h = H[t] { g() } }

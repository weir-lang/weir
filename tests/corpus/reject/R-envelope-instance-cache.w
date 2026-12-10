// corpus.md §5.K.7 R-envelope-instance-cache ❌ R-Envelope

// `helper[c]` and `helper[q]` are distinct instances; the envelope inferred for `helper[q]` (whose `finally` cannot abort) must not answer for `helper[c]` (cleanup-escape monitor). `helper[c]` and `helper[q]` are distinct instances: the envelope cached for `helper[q]`'s callback cannot stand in for `helper[c]`'s, whose `finally` cancels.
//~ ERROR R-Envelope @17
//~ UNCHECKED violation cleanup-escape
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
effect Ask { once op ask() -> Unit; }
handler Quiet for Ask { linear ask() cont k { resume k(()) } }
handler Cancelling for Ask { once ask() cont k { cancel k } }
effect Nop { tail op nop() -> Unit; }
handler H[a: Ask] for Nop { tail nop() { () } finally { a.ask() } }
fn helper[a: Ask](g: fn() -> Unit) -> Unit { with h = H[a] { g() } }
fn main() -> Unit {
    with c = Cancelling { with q = Quiet { with u = Catch {
        if false { helper[c](|| -> Unit { () }) } else { () };
        helper[q](|| -> Unit { () });
        helper[c](|| -> Unit { u.throw("y") })
    } } }
}
//| handler H[a: Ask] for Nop { tail nop() { () } finally { a.ask() } }
//| helper[q](|| -> Unit { () }); helper[c](|| -> Unit { u.throw("y") })

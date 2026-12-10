// corpus.md §5.K.6 R-on-abort-callback-abort ❌ R-Envelope

// A callback called from an `on_abort` block runs as cleanup and must not abort (cleanup-escape monitor).
//~ ERROR R-Envelope @15
//~ UNCHECKED violation cleanup-escape
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
struct R: linear { n: Int }
fn eat(r: R) -> Unit { discard r }
fn helper[t: Throw](g: fn() -> Unit) -> Unit {
    let r = R { n: 1 };
    t.throw("x") on_abort { g(); eat(r) };
    eat(r)
}
fn main() -> Unit {
    with t = Catch { with u = Catch { helper[t](|| -> Unit { u.throw("y") }) } }
}
//| t.throw("x") on_abort { g(); eat(r) };

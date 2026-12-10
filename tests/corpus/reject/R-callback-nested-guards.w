// corpus.md §5.K.8 R-callback-nested-guards ❌ R-Envelope

// An abort from `g` would cross two guards that both destroy `x`, so `helper`'s envelope for `g` excludes A (object-liveness monitor).
//~ ERROR R-Envelope @13
//~ UNCHECKED violation object-liveness
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
struct G: destruct { n: Int } drop { event("drop") }
fn helper(g: fn() -> Unit) -> Unit {
    let x = G { n: 1 };
    { g() on_abort { destroy x; }; () } on_abort { destroy x; };
    destroy x
}
fn main() -> Unit { with t = Catch { helper(|| -> Unit { t.throw("x") }) } }
//| { g() on_abort { destroy x; }; () } on_abort { destroy x; };

// corpus.md §5.K.7 R-fnvalue-alias-onabort ❌ R-Envelope

// The alias `h` is called in an `on_abort` block, which admits no A edge (cleanup-escape monitor). `h` names callback `g`'s code (decision 751), so its call in the guard limits `g`'s envelope without A, and `main`'s throwing closure is outside it.
//~ ERROR R-Envelope @16
//~ UNCHECKED violation cleanup-escape
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
struct R: linear { n: Int }
fn eat(r: R) -> Unit { discard r }
fn helper[t: Throw](g: fn() -> Unit) -> Unit {
    let r = R { n: 1 };
    let h = g;
    t.throw("x") on_abort { h(); eat(r) };
    eat(r)
}
fn main() -> Unit {
    with t = Catch { with u = Catch { helper[t](|| -> Unit { u.throw("y") }) } }
}
//| let h = g; t.throw("x") on_abort { h(); eat(r) };

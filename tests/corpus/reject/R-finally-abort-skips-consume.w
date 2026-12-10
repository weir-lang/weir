// corpus.md §5.K.8 R-finally-abort-skips-consume ❌ R-Linear

// The inner `with`'s `finally` throws to `Catch`, skipping `discard v` (linear monitor). `H`'s `finally` throws to `Catch` after the inner `with`, skipping `discard v`.
//~ ERROR R-Linear @12
//~ UNCHECKED violation linear
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
struct Tok: linear { n: Int }
effect Nop { tail op nop() -> Unit; }
handler H[t: Throw] for Nop { tail nop() { () } finally { t.throw("fin") } }
fn main() -> Unit {
    let v = Tok { n: 1 };
    with c = Catch { with h = H[c] { () }; discard v };
    ()
}
//| with c = Catch { with h = H[c] { () }; discard v };
